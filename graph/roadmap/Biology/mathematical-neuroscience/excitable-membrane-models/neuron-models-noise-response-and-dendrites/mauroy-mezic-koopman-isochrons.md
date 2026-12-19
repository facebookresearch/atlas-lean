# Mauroy-Mezic Koopman eigenfunction characterization of isochrons

The asymptotic phase of a stable limit cycle is the argument of a Koopman eigenfunction, computable as a Fourier average of observables along trajectories; hence the isochrons are level sets of this eigenfunction throughout the basin.

Let $\dot x = F(x)$ on $\mathbb{R}^n$ with $F$ smooth have a hyperbolic stable limit cycle $\Gamma$ of period $T > 0$ and basin $B(\Gamma)$, with flow $\phi_t$, and let $\omega = 2\pi/T$. Let $f$ be a continuous observable whose first Fourier coefficient along $\Gamma$ is nonzero.

**Theorem (Mauroy and Mezic, 2012).** Under the hypotheses above, for every $x \in B(\Gamma)$ the limit

$$
f^\ast_\omega(x) = \lim_{t \to \infty} \frac{1}{t} \int_0^t f\big(\phi_s(x)\big)\, e^{-i\omega s}\, ds
$$

exists, is a Koopman eigenfunction with eigenvalue $i\omega$, and is nonzero; its argument $\arg f^\ast_\omega(x)$ equals the asymptotic phase of $x$ up to a constant, so the isochrons of $\Gamma$ are the level sets of $\arg f^\ast_\omega$ on the whole basin.

## Depends on

None.

## Proof depends on

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Koopman semigroup and its eigenfunctions on the basin of a limit cycle.
2. Convergence of Fourier averages and the eigenfunction property.
3. Isochrons as level sets of the phase eigenfunction and agreement with the stable foliation.

## Sources

- [A. Mauroy and I. Mezic, *On the use of Fourier averages to compute the global isochrons of (quasi)periodic dynamics*, Chaos 22 (2012), 033112](https://doi.org/10.1063/1.4736859)
