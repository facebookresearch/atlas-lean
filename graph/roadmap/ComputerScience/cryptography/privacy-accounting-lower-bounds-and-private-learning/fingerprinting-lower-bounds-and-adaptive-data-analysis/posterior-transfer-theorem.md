# Transfer theorem for (ε, δ)-differential privacy

Let $P$ be a probability measure on a
measurable space $\mathcal X$, let $n \ge 1$ and $k$ be natural numbers, and let $Q$ be a
measurable space of queries, each query $q$ giving the linear query $\varphi_q$, a function from
$\mathcal X$ to $[0, 1]$, where $(q, x) \mapsto \varphi_q(x)$ is jointly measurable. A mechanism is
a family of Markov kernels $M_j$ that answer round $j$ with a real number, from the data set
$S \in \mathcal X^n$, the transcript of the earlier rounds and the query $q_j$; an analyst is a
family of Markov kernels $A_j$ that choose the query of round $j$ from the transcript of the
earlier rounds; and the transcript law at $S$ is the law of the transcript $((q_j, a_j))_{j < k}$
of $k$ rounds, as defined for the transcript of an adaptive interaction. Write
$q(S) = \frac{1}{n} \sum_{i=1}^{n} \varphi_q(S_i)$ and $q(P) = \int \varphi_q \, dP$. Suppose that

* the mechanism is $(\varepsilon, \delta)$-differentially private: for every analyst, all data
  sets $S$ and $S'$ that differ in at most one row (equal data sets included) and every
  measurable set $E$ of transcripts, the transcript law at $S$ gives $E$ probability at most
  $e^{\varepsilon}$ times the probability that the transcript law at $S'$ gives it, plus $\delta$;
* the mechanism is $(\alpha, \beta)$-sample accurate: for every analyst and every probability
  measure $P'$ on $\mathcal X$, with $S \sim P'^n$ and then the transcript, the event that
  $\alpha \le |q_j(S) - a_j|$ for some round $j$ has probability at most $\beta$.

Then for every analyst and all real $c$ and $d$ with $0 < c \le 1$ and $0 < d$, with $S \sim P^n$
and then the transcript, the event that $\alpha + (e^{\varepsilon} - 1) + c + 2d < |a_j - q_j(P)|$
for some round $j$ has probability at most $\beta / c + \delta / d$, computed in $[0, \infty]$.
Here $\varepsilon$ and $\alpha$ are any real numbers and $\beta, \delta \in [0, \infty]$. The
source's events $\max_j |q_j(S) - a_j| \ge \alpha$ and $\max_j |a_j - q_j(P)| > t$ are read as
"for some round $j$", so both are empty when $k = 0$.

## Sources

- C. Jung, K. Ligett, S. Neel, A. Roth, S. Sharifi-Malvajerdi, M. Shenfeld, "A New Analysis of Differential Privacy's Generalization Guarantees", ITCS (2020), arXiv:1909.03577v2, Definitions 2.1 and 2.2, Lemmas 3.2–3.4 and Theorem 3.5. The source states Theorem 3.5 for every $c > 0$; the declaration states it for $0 < c \le 1$. The source's $1/n$ presupposes $n \ge 1$. The source's proofs are written for discrete distributions and do not prove the cases $\alpha < 0$, $\varepsilon < 0$ and answers outside $[-\alpha, 1 + \alpha]$. Modelling the analyst and the mechanism by kernels on the transcript, and taking the queries from a measurable family, is this formalization's choice.
