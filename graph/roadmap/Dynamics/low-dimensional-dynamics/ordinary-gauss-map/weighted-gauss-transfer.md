# The real weighted Gauss transfer series

Equip $I=[0,1]$ with $d(x,y)=|\log(1+x)-\log(1+y)|$. Let $s=(s_k)_{k\ge1}$ be a bounded sequence of nonnegative real numbers. For each real-valued function $f$ on $I$ that is Lipschitz for $d$, define its weighted Gauss transfer pointwise by

$$
(L_s f)(y)=\sum_{k=1}^{\infty}s_k j_k(y)f(b_k(y)),\qquad y\in I,
$$

where $b_k(y)=1/(k+y)$ is the continuous extension to $I$ of the inverse branch for digit $k$ on $[0,1)$, and $j_k(y)=(k+y)^{-2}$ is its absolute derivative.

## Depends on

- [Inverse intervals and distortion for the Gauss map](inverse-intervals.md)
- [Bounded real sequences](../../../Analysis/sequences-and-series/limits-of-real-sequences/bounded.md)

## Proof depends on

None.

## Sources

- Université de Paris Sud–Orsay, Dynamical Systems 2026, TD 04: Cone contraction and spectral gap (2026 exercise sheet), https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf, p. 2, definition preceding Problem 1 in “A family of operators associated with the Gauss map.”
