# Drinfeld–Vlăduț asymptotic bound

For every prime power $q$, the Ihara constant $A(q) = \limsup_{g \to \infty} N_q(g)/g$ satisfies the Drinfeld–Vlăduț upper bound $A(q) \le \sqrt{q} - 1$.

For a prime power $q$ and integer $g \ge 1$, let $N_q(g)$ denote the maximum number of $\mathbb{F}_q$-rational points among all smooth, projective, geometrically irreducible curves of genus $g$ over $\mathbb{F}_q$. Define **Ihara's constant** by

$$
A(q) = \limsup_{g \to \infty} \frac{N_q(g)}{g}.
$$

Then the **Drinfeld–Vlăduț bound** asserts that

$$
A(q) \le \sqrt{q} - 1.
$$

This improves on the trivial Hasse–Weil asymptotic bound $A(q) \le 2\sqrt{q}$ by a factor strictly greater than $2$ for every prime power $q \ge 2$.

## Depends on

- [Weil explicit-formula upper bound for rational points on curves](weil-explicit-formulas-for-curves.md)
- [Abstract Ihara constant of a sequence](../../../NumberTheory/function-fields/ihara-constant/ihara-constant-of.md)

## Proof depends on

- [Weil explicit-formula upper bound for rational points on curves](weil-explicit-formulas-for-curves.md)

## Expansion

Apply Serre's explicit-formula inequality with the Fejér kernel coefficients $c_m = (1 - m/d)\, q^{-m/2}$ (so $\psi(\theta) = \frac{1}{d}|\sum_{k=0}^{d-1} q^{-k/2} e^{ik\theta}|^2$ or equivalently standard Fejér weights $c_m = 1 - m/(d+1)$ with $q^{-m/2}$): dividing by $g$ and letting $g \to \infty$ first, then $d \to \infty$, yields $A(q) \le \lim_{d \to \infty} 1/\Psi_d(q^{-1/2}) = \sqrt{q} - 1$.

## Sources

- S. G. Vlăduț and V. G. Drinfeld, "Number of points of an algebraic curve", *Functional Analysis and Its Applications* **17** (1983), 53–54, [doi:10.1007/BF01083182](https://doi.org/10.1007/BF01083182).
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 7.1.3.
