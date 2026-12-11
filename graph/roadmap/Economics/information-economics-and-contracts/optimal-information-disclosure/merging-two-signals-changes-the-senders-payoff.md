# Merging two signals changes the sender's payoff by a product of differences

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), let $\langle \sigma, S \rangle$ be a disclosure rule and $s_1 \ne s_2$ two signals with $q_{s_1}, q_{s_2} > 0$ and posterior payoffs $(\bar\pi_1, \bar v_1)$ and $(\bar\pi_2, \bar v_2)$. Let $\hat\sigma$ be the rule that replaces $s_1$ and $s_2$ by a single signal $s$ with $\hat\sigma_s(i) = \sigma_{s_1}(i) + \sigma_{s_2}(i)$ for every $i$ and agrees with $\sigma$ on the other signals. Then

$$
U_S(\hat\sigma) - U_S(\sigma) = -\frac{q_{s_1} q_{s_2}}{q_{s_1} + q_{s_2}} (\bar\pi_1 - \bar\pi_2)(\bar v_1 - \bar v_2) .
$$

In particular, merging two strictly unordered signals strictly raises the Sender's payoff and merging two strictly ordered signals strictly lowers it. Applied to two prospects $i \ne j$ that the rule reveals by separate signals, pooling them into one signal raises the Sender's payoff (strictly) if they are (strictly) unordered and lowers it (strictly) if they are (strictly) ordered: the change is $-\frac{p_i p_j}{p_i + p_j} (\pi_i - \pi_j)(v_i - v_j)$.

## Proof sketch

The merged signal is sent with probability $q = q_{s_1} + q_{s_2}$ and has posterior payoffs

$$
\big((q_{s_1} \bar\pi_1 + q_{s_2} \bar\pi_2)/q, (q_{s_1} \bar v_1 + q_{s_2} \bar v_2)/q\big);
$$

the other signals are unchanged. So the change in $U_S$ is

$$
\frac{(q_{s_1} \bar\pi_1 + q_{s_2} \bar\pi_2)(q_{s_1} \bar v_1 + q_{s_2} \bar v_2)}{q_{s_1} + q_{s_2}} - q_{s_1} \bar\pi_1 \bar v_1 - q_{s_2} \bar\pi_2 \bar v_2 = -\frac{q_{s_1} q_{s_2}}{q_{s_1} + q_{s_2}} (\bar\pi_1 - \bar\pi_2)(\bar v_1 - \bar v_2) .
$$

For strictly unordered points the two differences are nonzero and of opposite signs, so the product is negative; for strictly ordered points they are nonzero and of the same sign; for unordered points the product is at most $0$, and for ordered points at least $0$. A signal that reveals prospect $i$ alone has probability $p_i$ and posterior payoffs $(\pi_i, v_i)$.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

None: the proof is a direct computation.

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, the gain from pooling (4) and Lemma 1, stated there for two prospects; the proof of Lemma 2 applies the same computation to two signals. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
