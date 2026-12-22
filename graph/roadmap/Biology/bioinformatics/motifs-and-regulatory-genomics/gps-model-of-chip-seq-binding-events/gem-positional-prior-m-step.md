# GEM M-step with a k-mer positional prior

In GEM's mixture model of ChIP-Seq reads, the M-step with a positional prior lowers each event's effective read count by a sparseness pseudo-count $\alpha_s$, raises it by an event-specific pseudo-count $\alpha_m < \alpha_s$, truncates at zero and normalizes. When some event survives, this update is the unique maximizer of the truncated objective among simplex vectors positive on the surviving events.

Let the reads $n$ range over a finite set and the candidate events $m$ over a finite set. Fix real mixture weights $\pi_m$ and real read likelihoods $p(r_n \mid m)$. The E-step [responsibility](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/responsibility.md) of event $m$ for read $n$ is

$$
\gamma(z_n = m) = \frac{\pi_m\, p(r_n \mid m)}{\sum_{m'} \pi_{m'}\, p(r_n \mid m')},
$$

taken to be $0$ when the denominator is $0$. The effective read count of event $m$ is $N_m = \sum_n \gamma(z_n = m)$. Fix a sparseness parameter $\alpha_s$ and event-specific parameters $\alpha_m$ with $0 \le \alpha_m < \alpha_s$. The [surviving weight](survivor-weight.md) of event $m$ at the motif-adjusted counts $N + \alpha$ is $w_m = \max(N_m + \alpha_m - \alpha_s, 0)$, and the update is the [GPS M-step](m-step.md) at those counts,

$$
\hat\pi_m = \frac{\max(0,\; N_m - \alpha_s + \alpha_m)}{\sum_{m'} \max(0,\; N_{m'} - \alpha_s + \alpha_{m'})}.
$$

For real weights $x_m$, the truncated objective is $Q(x) = \sum_{m : w_m > 0} w_m \log x_m$.

**Theorem.** Suppose $N_m > \alpha_s - \alpha_m$ for at least one event $m$. Then:

1. $\hat\pi_m = w_m / \sum_{m'} w_{m'}$ for every $m$, and $\hat\pi$ is a [probability distribution](../../../../Probability/not-yet-classified/is-dist.md) on the events;
2. $\hat\pi_m > 0$ whenever $w_m > 0$;
3. $\hat\pi_m = 0$ if and only if $N_m \le \alpha_s - \alpha_m$; in particular $\hat\pi_m = 0$ whenever $N_m = 0$;
4. for every probability distribution $x$ on the events with $x_m > 0$ whenever $w_m > 0$, $Q(x) \le Q(\hat\pi)$, with equality only when $x = \hat\pi$.

## Remarks

The source's claims beyond the statement above.

- Of the prior: "we place a negative Dirichlet prior [8], [46] p(π) on binding event probabilities π", "where α s is the uniform sparse prior parameter governing the degree of sparseness, α s >0; α m denotes the binding event specific prior parameter and its value is proportional to C m, the positional prior count underlying event m", "where μ is a parameter to tune the effect of motif based prior, 0≤ μ <1", and "The parameter α m is scaled such that all the values of possible α m will be less than α s" (Guo, Mahony and Gifford, Methods, "Binding event prediction with a positional prior"). "The position-specific prior for a sequence base is defined as the number of positive set sequences that contain one of the enriched k-mers whose binding offsets match that base" (Methods, "Positional prior generation").
- Of the update: "Intuitively, the effective read count of an event is decreased by a pseudo-count α s for the sparseness penalty, and is increased by a pseudo-count α m for the k-mer motif at position m. If for event m, the value of π m becomes zero, the model is restructured to eliminate it [46]" (Methods, "Binding event prediction with a positional prior").

## Sources

- Y. Guo, S. Mahony and D. K. Gifford, "High resolution genome wide binding event finding and motif discovery reveals transcription factor spatial binding constraints", *PLoS Computational Biology* 8 (2012), e1002638, Methods sections "Positional prior generation" and "Binding event prediction with a positional prior", <https://doi.org/10.1371/journal.pcbi.1002638> (PMC3415389).
