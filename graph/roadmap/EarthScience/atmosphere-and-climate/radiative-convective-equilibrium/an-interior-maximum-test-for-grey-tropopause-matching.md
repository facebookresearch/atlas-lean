# An interior maximum test for grey tropopause matching

The Komabayashi–Ingersoll question concerns a constraint at the tropopause:
how large a net upward infrared flux can match the radiative stratosphere?
Use [Ingersoll’s grey matching relation](ingersoll-tropopause-matching.md).
Fix the relative humidity fraction $0 < \mu\le 1$, the mass absorption
coefficient $K>0$, gravity $g>0$, the molecular weights $m,m_v>0$ of the
mixture and vapour, and the Stefan–Boltzmann constant $\sigma>0$.

Let $I\subseteq(0,\infty)$ be an interval of admissible tropopause temperatures
with nonempty interior. Let the saturation pressure $P_s$ be positive and
continuously differentiable on $I$. Put

$$
P_0=\frac{2mg}{3\mu K m_v},\qquad
F(T)=\frac{2\sigma T^4}{1+P_s(T)/P_0}.
$$

At each interior point of $I$, the derivative $F'(T)$ has the sign of

$$
4\bigl(P_0+P_s(T)\bigr)-T P_s'(T).
$$

An interior maximum requires this expression to vanish. A change from
strictly positive just below the point to strictly negative just above it
suffices for a strict local maximum.

For the illustrative law $P_s(T)=A T^b$ with real $A>0$ and $b>4$ on
$(0,\infty)$, the flux tends to zero both as $T\downarrow 0$ and as
$T\to\infty$. It increases strictly up to $T_*$ and decreases strictly
afterwards, with unique global maximum

$$
T_*=\left(\frac{4P_0}{A(b-4)}\right)^{1/b},\qquad
F(T_*)=2\sigma T_*^4\frac{b-4}{b}.
$$

On a closed subinterval of positive temperatures the maximizer for this law
is $T_*$ if included, and otherwise the nearer endpoint. An excluded endpoint
can give a supremum without a maximum. The power law is a model assumption,
not an empirical saturation fit. The substitution for $P_0$ excludes $\mu=0$.

The matching curve alone does not say whether a convective column below the
tropopause can supply the maximizing flux at that temperature. This requires
an admissible lower-column profile with the prescribed interface conditions.

## Depends on

- [Ingersoll’s grey tropopause matching relation](ingersoll-tropopause-matching.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real powers of nonnegative numbers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers-of-a-nonnegative-real-number/restricting-the-real-power-to-nonnegative-bases.md)

## Proof depends on

- [Fermat’s theorem at a local maximum](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for strict monotonicity on either side of the peak.

## Sources

- A. P. Ingersoll, [*The Runaway Greenhouse: A History of Water on Venus*](https://authors.library.caltech.edu/3987/1/INGjas69c.pdf), J. Atmos. Sci. 26 (1969), §2, pp. 1192–1193, (2a)–(4) (not read; unverified), Fig. 1 (not read; unverified) and the discussion of convection following Table 1’s introduction (not read; unverified), for the distinction between the stratospheric constraint and flux supplied from below.
- C. Goldblatt and A. J. Watson, [*The Runaway Greenhouse: implications for future climate change, geoengineering and planetary atmospheres*](https://arxiv.org/abs/1201.1593v1), arXiv:1201.1593v1 (2012), §2b–c, pp. 4–8, especially (2.2) (not read; unverified), and pp. 9–10, Figs. 5–6 (not read; unverified). This preprint is a guide to the terminology and the distinction between a turning point and an asymptote, not a proof of a ceiling.

The derivative test and the power-law example are derived here.
