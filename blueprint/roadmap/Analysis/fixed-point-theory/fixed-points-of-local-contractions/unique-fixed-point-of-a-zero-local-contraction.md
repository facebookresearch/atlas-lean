# Unique fixed point of a 0-local contraction

Let $T : F \to F$ be a [$0$-local contraction](local-contraction-with-respect-to-a-family-of-semidistances.md) with
respect to a family $D = (d_j)_{j\in J}$ of semidistances, with coefficients $\beta_j \in [0, 1)$, and assume $F$ is
$\sigma$-Hausdorff and sequentially $\sigma$-complete. Then $T$ has a unique fixed point $f^\star \in F$, and for every $f \in F$ the
sequence $(T^n f)$ converges to $f^\star$ in the $\sigma$-topology. The index set $J$ may be uncountable, and
$\sup_j \beta_j = 1$ is allowed.

The proof applies [the fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)
to the $T$-invariant, $\sigma$-bounded, $\sigma$-closed set

$$F(f) = \{g \in F : d_j(g, f) \le d_j(Tf, f)/(1 - \beta_j) \text{ for all } j\} .$$

## Depends on

- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md)

## Proof depends on

- [Fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Corollary 2.1 with Remarks 2.3 and 2.4, and the discussion after Corollary 2.1 (comparison with Rincón-Zapatero and Rodríguez-Palmero, 2003 and 2009, and Matkowski and Nowak, 2008).
