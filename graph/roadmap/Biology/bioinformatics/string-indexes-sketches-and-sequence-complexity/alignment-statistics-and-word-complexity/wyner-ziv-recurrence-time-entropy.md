# Wyner-Ziv recurrence times and entropy of stationary sources

For a stationary ergodic source, the waiting time until the first n symbols reappear grows like exp(nH), and the longest past match of the future grows like log N / H, where H is the entropy rate; this underlies the optimality of sliding-window Lempel–Ziv compression.

Let $(X_k)_{k\in\mathbb Z}$ be a stationary ergodic process on a finite alphabet with entropy rate $H>0$. Let $R_n=\min\{j\ge1:\ X_{-j+1}^{-j+n}=X_1^n\}$ be the recurrence time of the block $X_1^n$ in the past, and $L_N$ the largest $\ell$ such that $X_1^\ell$ occurs in the window $X_{-N+1}^{0}$.

**Theorem (Wyner–Ziv, 1989).** Under the hypotheses above,

$$
\frac{\log R_n}{n}\ \longrightarrow\ H\qquad\text{and}\qquad\frac{L_N}{\log N}\ \longrightarrow\ \frac1H\qquad\text{in probability}.
$$

Almost sure versions were proved later by Ornstein and Weiss. The proof combines Kac's lemma on mean recurrence times with the Shannon–McMillan–Breiman theorem, and it implies that the sliding-window Lempel–Ziv code attains the entropy rate.

## Depends on

None.

## Proof depends on

- [Lempel-Ziv complexity is O(n / log n)](../../../../ComputerScience/string-algorithms/lempel-ziv-parsings/lempel-ziv-complexity-bound.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Recurrence times, match lengths and their duality.
2. Kac's lemma and Shannon-McMillan-Breiman to bound recurrence times.
3. Limits (1/n) log R_n -> H and match length ~ log N / H; application to LZ77.

## Sources

- [A. D. Wyner and J. Ziv, *Some asymptotic properties of the entropy of a stationary ergodic data source with applications to data compression*, IEEE Transactions on Information Theory (1989)](https://doi.org/10.1109/18.45281)
