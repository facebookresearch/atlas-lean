# Interior and exterior mass at an observation radius

For a radial volume density with normalized Newtonian potential in $\mathbb R^n$, $n\ge3$, the profile at each $r>0$ is

$$U(r)=-\frac{1}{n-2}\left(r^{2-n}\int_0^r s^{n-1}F(s)\,ds+\int_r^\infty sF(s)\,ds\right).$$

The density inside the observation radius enters with the point-mass factor $r^{2-n}$. The exterior contribution is an integral of $sF(s)$, not an additional enclosed-mass term.

## Depends on

- [Newtonian volume potential of a radial source](newtonian-volume-potential-of-a-radial-source.md)

## Proof depends on

- [Constant potential in a radial cavity](constant-potential-in-a-radial-cavity.md): apply the closed-cavity value at the splitting radius to the outer part. The density's value on the splitting sphere does not affect a volume integral.
- [Exterior potential from the total volume mass](exterior-potential-from-the-total-volume-mass.md): evaluate the potential of the inner part at the splitting radius using its total mass.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=269), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.1, split of the density immediately after (7.3.2), and (7.3.3), p. 259, using (7.3.1)–(7.3.2), pp. 258–259.
