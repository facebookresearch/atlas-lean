# Rubio-Ramirez-Waggoner-Zha global identification of SVARs

For structural VARs with linear restrictions on transformations of the structural parameters, a rank condition on the restriction matrices gives global identification, and exactly identified zero-restriction models are characterized by a simple rank ordering.

**Setting.** Use the transposed convention $y_t'A_0=x_t'A_++e_t'$, where $x_t$ stacks the lags, so observationally equivalent structural parameters have the form $(A_0Q,A_+Q)$ for an orthogonal $Q$. Let $f$ be a $k\times n$ transformation with $f(A_0Q,A_+Q)=f(A_0,A_+)Q$. Impose $Q_j f(A_0,A_+)e_j=0$ for $j=1,\dots,n$ and normalize column signs. Let $M_j(f)$ stack $Q_jf$ over the $j\times n$ block $[I_j\ 0]$.

**Theorem (Rubio-Ramírez, Waggoner and Zha 2010, rank criterion).** At an admissible structural parameter, if $\operatorname{rank}M_j(f(A_0,A_+))=n$ for every $j$, the structural parameter is globally identified up to column signs. For the generic exact-identification application require the rank criterion almost everywhere on the restricted model as well as existence for almost every reduced form; the raw count $q_j=n-j$ by itself does not verify these conditions.

## Depends on

- [Structural vector autoregression and identifying restrictions](structural-var-model.md)

## Proof depends on

None.

## Expansion

- Reduce identification to uniqueness of an orthogonal $Q$ mapping one admissible parameter to another.
- Determine the columns of $Q$ recursively: column $j$ must lie in the null space of the restrictions and be orthogonal to earlier columns, unique up to sign under the rank condition.
- For exact identification, count dimensions to show $q_j=n-j$ gives a one-dimensional solution space at each step for generic parameters.

## Sources

- J. F. Rubio-Ramirez, D. F. Waggoner and T. Zha (2010), [Structural Vector Autoregressions: Theory of Identification and Algorithms for Inference](https://doi.org/10.1111/j.1467-937x.2009.00578.x), Review of Economic Studies 77, 665-696.
