# Exponential separation between deterministic and randomized equality complexity

Relaxing determinism to bounded-error public-coin randomness collapses the communication complexity of $\mathrm{EQ}_n$ from $D(\mathrm{EQ}_n) \ge n$ (exact $n + 1$ for $n \ge 1$) to $O(\log(1/\varepsilon))$ bits (and $O(\log n + \log(1/\varepsilon))$ with private coins).

## Statement

For every integer $n \ge 1$ and every error bound $0 < \varepsilon \le 1/2$, the equality function $\mathrm{EQ}_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ satisfies

$$
D(\mathrm{EQ}_n) = n + 1 \ge n, \qquad R_{\varepsilon}^{\mathrm{pub}}(\mathrm{EQ}_n) \le \lceil \log_2(1/\varepsilon) \rceil + 1.
$$

Moreover, even without shared randomness, private-coin bounded-error randomized protocols achieve

$$
R_{\varepsilon}^{\mathrm{priv}}(\mathrm{EQ}_n) = O\bigl(\log n + \log(1/\varepsilon)\bigr),
$$

giving an exponential separation $D(\mathrm{EQ}_n) = \Omega(n)$ versus $R_{\varepsilon}^{\mathrm{priv}}(\mathrm{EQ}_n) = O(\log n)$ for every fixed $\varepsilon \in (0, 1/2)$ and an unbounded separation versus $R_{\varepsilon}^{\mathrm{pub}}(\mathrm{EQ}_n) = O_{\varepsilon}(1)$.

## Proof

The deterministic lower bound $D(\mathrm{EQ}_n) \ge n$ follows independently from both the log-rank lower bound on $M_{\mathrm{EQ}_n} = I_{2^n}$ and the size-$2^n$ diagonal fooling set $S_n$ (and equals $n + 1$ for $n \ge 1$). Removing determinism and allowing public coins with error $\varepsilon \in (0, 1/2]$ yields $R_{\varepsilon}^{\mathrm{pub}}(\mathrm{EQ}_n) \le k + 1$ with $k = \lceil \log_2(1/\varepsilon) \rceil$ via the $k$-fold inner-product protocol (or the random-hash protocol). Applying Newman's theorem converts any public-coin protocol of cost $c$ and error $\varepsilon / 2$ on inputs of length $n$ into a private-coin protocol of error at most $\varepsilon$ and cost $c + O(\log(n / \varepsilon))$, yielding

$$
R_{\varepsilon}^{\mathrm{priv}}(\mathrm{EQ}_n) = O\bigl(\log n + \log(1/\varepsilon)\bigr).
$$

## Depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Randomized communication complexity](../randomized-communication-protocols/rand-complexity.md)
- [Error probability of a private-coin protocol](../randomized-communication-protocols/private-error-prob.md)

## Proof depends on

- [Log-rank lower bound for equality](equality-log-rank-lower-bound.md)
- [Diagonal fooling set for equality](diagonal-fooling-set-for-equality.md)
- [Error amplification for the inner-product equality protocol](repeated-inner-product-equality-error-amplification.md)
- [Deterministic communication complexity of equality](../deterministic-communication-protocols/comm-complexity-eq-fn.md)
- [Randomized communication complexity of equality](../randomized-communication-protocols/rand-complexity-eq-fn-le.md)
- [Error probability of a private-coin protocol](../randomized-communication-protocols/private-error-prob.md)
- [Newman's theorem](../randomized-communication-protocols/newman-private-coins.md)

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Sections 3.2–3.3, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- I. Newman, "Private vs. common random bits in communication complexity", *Information Processing Letters* 39(2):67–71, 1991, [https://doi.org/10.1016/0020-0190(91)90157-D](https://doi.org/10.1016/0020-0190(91)90157-D).
