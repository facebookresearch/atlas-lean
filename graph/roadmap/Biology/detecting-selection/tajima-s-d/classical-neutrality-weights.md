# Weights of classical spectrum estimators and tests

For a sample of $n\ge 2$ sequences, let $r^A$ be the raw weight vector for estimator
$\hat\theta_A$. For class estimates $t_i$ the convention is

$$
\hat\theta_A=\sum_i w_i^A t_i,\qquad
w_i^A=\frac{r_i^A}{\sum_j r_j^A}.
$$

Use a row only when its sum is positive. The weights multiply the class estimates,
not the site counts.

With an outgroup, the class estimate is $i\xi_i$, where $\xi_i$ counts sites with
$i$ derived copies, $1\le i<n$. The basic rows are

$$
r_i^S=1/i,\qquad r_i^\pi=n-i,\qquad r_i^H=i,\qquad
r_i^{\xi_1}=\mathbf 1_{i=1},\qquad
r_i^{\eta_1}=(n-i)\mathbf 1_{i\in\{1,n-1\}}.
$$

Here $S$ denotes the number of segregating sites, $\pi$ the mean number of pairwise
differences, $H$ the label of Fay and Wu's estimator, and $\mathbf 1$ an indicator.
For $A\in\{S,\pi\}$, the row $A-\xi_1$ is row $A$ with entry $1$ set to zero; the row
$A-\eta_1$ sets both entries $1,n-1$ of $A$ to zero. These changes precede normalization.

Without an outgroup, the class estimate is $\eta_i/\phi_i$ for the folded count
$\eta_i$, $1\le i\le\lfloor n/2\rfloor$. For $d_i=1+\mathbf 1_{2i=n}$, the folded rows are

$$
r_i^{S,*}=\phi_i=\frac{n}{d_i\,i(n-i)},\qquad
r_i^{\pi,*}=\frac{n}{d_i},\qquad r_i^{\eta_1,*}=n\mathbf 1_{i=1},
$$

and $r^{S-\eta_1,*},r^{\pi-\eta_1,*}$ omit class $1$ by setting its weight to zero.
Normalize over the folded indices in this case.

An ordered pair $(A,B)$ denotes the test vector $w^A-w^B$, or the difference of
the separately normalized folded rows when both are given. Achaz's labels for the
numerators specify these pairs:

$$
\begin{aligned}
d &: (\pi,S), & h &: (\pi,H),\\
f &: (\pi,\xi_1), & f^* &: (\pi,\eta_1),\\
d_2 &: (S,\xi_1), & d_2^* &: (S,\eta_1),\\
y &: (\pi-\xi_1,S-\xi_1), & y^* &: (\pi-\eta_1,S-\eta_1).
\end{aligned}
$$

Each numerator is standardized only for positive variance under the neutral model.

## Depends on

- [Achaz's weighted estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-weighted.md)
- [Tajima's pairwise estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-pi.md)
- [Fay and Wu's estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-h.md)
- [A test from two estimators](../linear-and-optimal-neutrality-tests/linear-neutrality-test-sub.md)
- [Weighted estimators from the folded spectrum](folded-weighted-estimator.md)
- [Variance and standardization of folded estimators](folded-neutrality-test.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=136), p. 3 (estimators), p. 4 (Eq. (1) and the eight numerator definitions in the second paragraph below it), Eqs. (6), (8)–(9), (13)–(14), (16) and Table 1 (p. 24, weight columns).
