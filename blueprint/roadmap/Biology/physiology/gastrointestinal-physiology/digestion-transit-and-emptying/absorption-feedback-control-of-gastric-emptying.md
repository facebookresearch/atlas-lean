# Absorption-feedback control of gastric emptying

Moxon, Nimmegeers, Telen, Fryer, Van Impe and Bakalis model the nutrient mass $Stom_N(t)$ of a liquid meal in a
stomach, treated as a continuously stirred tank, by first-order emptying. This page takes $L,K_a,A_{max}>0$,
$Stom_{N0}\ge0$, and a prescribed measurable absorption rate $A:[0,\infty)\to[0,\infty)$. A solution is an absolutely
continuous $Stom_N$ on each finite time interval satisfying the following equation almost everywhere; this explicit
solution convention accommodates the discontinuous feedback switch:

$$\frac{dStom_N}{dt}(t) = -\gamma(t)\,Stom_N(t), \qquad Stom_N(0) = Stom_{N0},$$

controlled by the rate $A(t) = \int_0^L K_a\,SI_N(z, t)\,dz$ in the source, where $SI_N$ is integrable in $z$ and nonnegative,
and $L$ is the length of the small intestine. With a given constant emptying rate $\gamma_0 \ge 0$, emptying stops while absorption exceeds $A_{max}$,

$$\gamma(t) = \begin{cases} 0, & A(t) > A_{max}, \\ \gamma_0, & \text{otherwise} \end{cases}$$

The source also proposes the smooth law $\gamma = \gamma_0\big[1 - 1/\big(1 + \exp(\tau_A(A(t) - A_{max}))\big)\big]$ as an approximation of
the switch, but with its stated value $\tau_A = 5 \times 10^6$ (a positive number) that expression tends to $\gamma_0$ when $A$
exceeds $A_{max}$ and to $0$ below it, the reverse of the switch; it is not used here. The page states the stomach compartment and the feedback law for a given absorption
rate $A$; the source computes $A$ from an advection–absorption model of the small intestine.

In the source, $\gamma_0$ is later made a function of chyme properties fitted to data; this page takes it as given. The
source states $\tau_A$ in g/s, which leaves the exponent of its smooth law dimensional.

## Depends on

## Proof depends on

## Sources

- T. E. Moxon, P. Nimmegeers, D. Telen, P. J. Fryer, J. Van Impe, S. Bakalis, "Effect of chyme viscosity and nutrient feedback mechanism on gastric emptying", *Chemical Engineering Science* 171 (2017), 318–330, section 2, Eqs. (1)–(2) and (6)–(8), <https://doi.org/10.1016/j.ces.2017.05.048>; equations read from the JATS MathML of the PubMed Central copy.
