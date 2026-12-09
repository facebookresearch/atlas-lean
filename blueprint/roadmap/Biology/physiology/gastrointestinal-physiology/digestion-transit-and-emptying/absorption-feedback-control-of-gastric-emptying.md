# Absorption-feedback control of gastric emptying

Moxon, Nimmegeers, Telen, Fryer, Van Impe and Bakalis model the nutrient mass `$Stom_N(t)$` of a liquid meal in a
stomach, treated as a continuously stirred tank, by first-order emptying. This page takes `$A_{max}>0$`,
`$Stom_{N0}\ge0$`, and a prescribed measurable absorption rate `$A:[0,\infty)\to[0,\infty)$`. Time-dependent
functions are represented on `$\mathbb{R}$`, with their values at negative times unrestricted; measurability
and nonnegativity of `$A$` are required on `$[0,\infty)$`. A solution is an absolutely
continuous `$Stom_N$` on every interval `$[0,T]$` with `$T\ge0$` satisfying the following equation almost
everywhere with respect to Lebesgue measure restricted to `$[0,\infty)$`; this explicit
solution convention accommodates the discontinuous feedback switch:

$$\frac{dStom_N}{dt}(t) = -\gamma(t)\,Stom_N(t), \qquad Stom_N(0) = Stom_{N0},$$

controlled by the rate `$A(t) = \int_0^L K_a\,SI_N(z, t)\,dz$` in the source, where `$L,K_a>0$`,
and, for every `$t\ge0$`, `$SI_N(\,\cdot\,,t)$` is Lebesgue-integrable and pointwise nonnegative on `$[0,L]$`,
and `$L$` is the length of the small intestine. The spatial data `$L$`, `$K_a$` and `$SI_N$` are supplied
with this integral identity holding at every nonnegative time; no intestinal evolution equation is imposed.
With a given constant emptying rate `$\gamma_0 \ge 0$`, emptying stops while absorption exceeds `$A_{max}$`,

$$\gamma(t) = \begin{cases} 0, & A(t) > A_{max}, \\ \gamma_0, & \text{otherwise} \end{cases}$$

The otherwise branch includes equality `$A(t)=A_{max}$`.
The stomach compartment and the discontinuous feedback law are specified for a supplied absorption rate `$A$`.
The source computes `$A$` from an advection–absorption model of the small intestine and later fits `$\gamma_0$` to chyme
properties; here `$A$` and `$\gamma_0$` are inputs. The smooth approximation printed as Eq. (8) is not adopted.

## Sources

- T. E. Moxon, P. Nimmegeers, D. Telen, P. J. Fryer, J. Van Impe, S. Bakalis, "Effect of chyme viscosity and nutrient feedback mechanism on gastric emptying", *Chemical Engineering Science* 171 (2017), 318–330, published version, section 2, Eqs. (1)–(2) and (6)–(7), <https://doi.org/10.1016/j.ces.2017.05.048>.
