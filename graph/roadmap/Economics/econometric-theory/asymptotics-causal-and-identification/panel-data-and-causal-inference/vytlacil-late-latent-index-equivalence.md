# Vytlacil equivalence of LATE assumptions and latent index models

Vytlacil proved that the independence and monotonicity assumptions of the local average treatment effect framework are equivalent to a nonparametric latent index selection model with an independent unobservable, so the two frameworks impose the same restrictions.

**Setting.** An instrument $Z$ with finite or countable support $\mathcal Z$ (possibly vector valued), with positive probability at each listed support point. The representing uniform variable may be constructed on an enlarged probability space. For general continuous instruments, impose a process/assignment condition that also controls the random-index evaluation $D(Z)$, not just independence of fixed coordinates. potential treatments $D(z)\in\{0,1\}$ for $z\in\mathcal Z$, potential outcomes $Y(0),Y(1)$ with exclusion built in, observed $D=D(Z)$, $Y=DY(1)+(1-D)Y(0)$.

- Imbens-Angrist assumptions: $(Y(0),Y(1),\{D(z)\}_{z\in\mathcal Z})$ is independent of $Z$, and for all $z,z'\in\mathcal Z$ either $D(z)\ge D(z')$ almost surely or $D(z)\le D(z')$ almost surely.
- Latent index model: $D(z)=1\{\nu(z)\ge U\}$ for a measurable $\nu$ and a random variable $U$ with $(Y(0),Y(1),U)$ independent of $Z$.

**Theorem (Vytlacil 2002).** A latent index model implies the Imbens-Angrist assumptions. Conversely, if the Imbens-Angrist assumptions hold, there exist $U$ and $\nu$, which can be taken as

$$
\nu(z)=\Pr(D=1\mid Z=z),\qquad U\sim\mathrm{Uniform}(0,1),
$$

such that the latent index model with $(Y(0),Y(1),U)$ independent of $Z$ satisfies $D(z)=1\{\nu(z)\ge U\}$ almost surely for each $z$, and so generates the same joint distribution of observables and potential outcomes.

## Expansion

- Show a latent index model yields independence and the uniform ordering of $D(z)$ by $\nu(z)$.
- Use monotonicity to show the events $\{D(z)=1\}$ are nested, ordered by $\Pr(D(z)=1)$.
- Construct $U$ from the nested events and verify uniformity and joint independence with potential outcomes from $Z$.

## Depends on

- [Potential outcomes with a binary instrument and compliance types](potential-outcomes-binary-instrument.md)

## Proof depends on

None.

## Sources

- [E. Vytlacil, Independence, Monotonicity, and Latent Index Models: An Equivalence Result, Econometrica 70 (2002), 331-341](https://doi.org/10.1111/1468-0262.00277)
