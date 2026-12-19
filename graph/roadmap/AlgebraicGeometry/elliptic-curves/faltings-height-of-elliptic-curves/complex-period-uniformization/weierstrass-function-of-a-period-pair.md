# The Weierstrass function of a period pair

For a period pair $L$ of real-linearly independent complex numbers with lattice $\Lambda$, define the complex-valued function on $\mathbb C$ by

$$
\wp_L(z)=\sum_{\lambda\in\Lambda}\left(\frac{1}{(z-\lambda)^2}-\frac{1}{\lambda^2}\right).
$$

The sum uses the unordered sum convention (zero for a nonsummable family) and $1/0=0$. The zero index is included. At lattice points this is a total function convention, not a prescription to remove the meromorphic poles.

## Sources

- Mathlib, [`PeriodPair.weierstrassP`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L263-L268), `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass`.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=93), 2nd ed., World Scientific, 2021, author’s version, Chapter III, §2, p. 88, for the classical series off the lattice.
