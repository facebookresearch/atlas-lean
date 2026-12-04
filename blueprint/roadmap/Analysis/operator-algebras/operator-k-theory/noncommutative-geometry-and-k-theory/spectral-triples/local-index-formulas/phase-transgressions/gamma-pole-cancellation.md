# Cancellation of a simple Euler-gamma pole

Let $m\in\mathbb N$, $z_0=-m$, and let I be holomorphic near z_0 with I(z_0)=0. The punctured product $\Gamma_E(z)I(z)$ has a holomorphic continuation through z_0, with value

$$\frac{(-1)^m}{m!}I'(z_0).$$

This value is a continuation value; it is not substitution into a regularized value of Gamma at its pole.

## Proof sketch

Euler gamma has a simple pole at −m with the stated residue. Use the holomorphic divided difference to write I=(z−z0)J with J holomorphic and J(z0)=I'(z0), and multiply by the local Laurent expansion of Gamma. The pole cancels and its residue coefficient gives the value.

## Depends on

- [Recurrence of the gamma function](../../../../../../special-functions/gamma-function/gamma-function-recurrence.md)
- [Analyticity of the Gamma function](../../../../../../special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../../../../../complex-analysis/cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md)
- [The divided differences at the base point are the Taylor coefficients](../../../../../../complex-analysis/cauchy-theory/isolated-singularities/iterate-dslope-self.md)

## Sources

- NIST Digital Library of Mathematical Functions, Version 1.2.8, release 2026-09-15 — [source edition](https://dlmf.nist.gov/5.2#i), Section5.2(i), paragraph following5.2.1: simple poles at −m and residue (−1)^m/m!.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Remark7.2 on removable gamma factors, p.110.
