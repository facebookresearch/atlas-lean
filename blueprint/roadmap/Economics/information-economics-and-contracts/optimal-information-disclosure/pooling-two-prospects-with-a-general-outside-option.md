# Pooling two prospects when the outside option has a general distribution

Modify [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md) so that the outside option $r$ has a general distribution function $G$ on $[0, 1]$, so that the Receiver accepts after signal $s$ with probability $G(\mathbb{E}[v \mid s])$ and the Sender's payoff is

$$
\sum_{s : q_s > 0} q_s\, \mathbb{E}[\pi \mid s]\, G(\mathbb{E}[v \mid s]).
$$

Let a rule reveal prospects $i \ne j$ by separate signals, and compare it with the rule that pools them into one signal $\hat s$ and is otherwise the same. Then the change in the Sender's payoff is

$$
-\frac{p_i p_j}{p_i + p_j} (\pi_i - \pi_j)\big(G(v_i) - G(v_j)\big) + (p_i + p_j)\, \mathbb{E}[\pi \mid \hat s]\, \big( G(\mathbb{E}[v \mid \hat s]) - \mathbb{E}[G(v) \mid \hat s] \big) .
$$

Suppose $G(v_i) \ne G(v_j)$ and $p_i \pi_i + p_j \pi_j \ge 0$. If $i$ and $j$ are unordered and $G$ is concave, pooling weakly raises the Sender's payoff, strictly if they are strictly unordered; if they are ordered and $G$ is convex, pooling weakly lowers it, strictly if they are strictly ordered.

## Proof sketch

The pooled signal has probability $p_i + p_j$ and posterior means $\mathbb{E}[\pi \mid \hat s] = (p_i \pi_i + p_j \pi_j)/(p_i + p_j)$ and $\mathbb{E}[v \mid \hat s]$; adding and subtracting $(p_i + p_j)\mathbb{E}[\pi \mid \hat s]\mathbb{E}[G(v) \mid \hat s]$ and computing as in [the merging identity](merging-two-signals-changes-the-senders-payoff.md) with $G(v)$ in place of $v$ gives the formula. Since $G$ is nondecreasing and $G(v_i) \ne G(v_j)$, $G(v_i) - G(v_j)$ has the sign of $v_i - v_j$, so the first term is nonnegative for unordered and nonpositive for ordered prospects, and strictly so for strictly unordered or strictly ordered ones. The bracket in the second term is nonnegative for concave and nonpositive for convex $G$, by Jensen's inequality, and $\mathbb{E}[\pi \mid \hat s] \ge 0$.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VIII.B, the Sender's payoff (17), the gain from pooling (18) and Lemma 11. This page adds the hypothesis that the pooled expected profit is nonnegative, which the sign of the second term in (18) uses. The source ties the strict conclusions to strict concavity or convexity of $G$; this page obtains them from strict unorderedness or orderedness together with $G(v_i) \ne G(v_j)$, which makes the first term strict. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
