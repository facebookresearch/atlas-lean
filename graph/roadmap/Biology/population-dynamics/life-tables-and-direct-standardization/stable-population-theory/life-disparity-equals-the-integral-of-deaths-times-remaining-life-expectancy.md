# Life disparity equals the integral of deaths times remaining life expectancy

The number of life-years lost to death, $e^\dagger = -\int_0^\infty \ell \ln \ell$, equals the integral over age of the density of deaths times the remaining life expectancy at that age.

Let $\mu \ge 0$ be a force of mortality, integrable on every interval $[0, x]$, with [survival](../../life-tables/survival.md) $\ell(x) = \exp\bigl(-\int_0^x \mu\bigr)$ and [life expectancy at birth](../../life-tables/life-expectancy.md) $e_0 = \int_0^\infty \ell < \infty$. Let $d(a) = \mu(a)\ell(a)$ be the distribution of deaths, $e(a) = \int_a^\infty \ell(x)\,dx \big/ \ell(a)$ the remaining life expectancy at age $a$, and $e^\dagger = -\int_0^\infty \ell(a) \ln \ell(a)\,da$ the life disparity. Then

$$e^\dagger = \int_0^\infty d(a)\, e(a)\, da,$$

both sides lying in $[0, \infty]$. Hence [Keyfitz's life-table entropy](../../life-tables/keyfitz-entropy.md) is $H = e^\dagger / e_0 = \int_0^\infty d(a) e(a)\,da \big/ e_0$.

## Depends on

- [Survival](../../life-tables/survival.md)
- [Life expectancy at birth](../../life-tables/life-expectancy.md)
- [Keyfitz's life-table entropy](../../life-tables/keyfitz-entropy.md)

## Proof depends on

None.

## Sources

- J. M. Aburto, J.-A. Alvarez, F. Villavicencio and J. W. Vaupel, The threshold age of the lifetable entropy, Demographic Research 41 (2019), article 4, 83–102, <https://doi.org/10.4054/DemRes.2019.41.4>, Section 1 ("Goldman and Lord (1986) and Vaupel (1986) proved that $e^{\dagger}(t) = \int_{0}^{\infty} d(a, t) e(a, t) da$, where $d(a, t)$ represents the distribution of deaths and $e(a, t) = \int_{a}^{\infty} \ell(x, t) dx / \ell(a, t)$ the remaining life expectancy at age $a$"); quoted from the authors' preprint arXiv:1901.07963 (version of 24 January 2019, titled "The threshold age of Keyfitz' entropy"), Section 1.
- Original results: N. Goldman and G. Lord, A new look at entropy and the life table, Demography 23 (1986), 275–282; J. W. Vaupel, How change in age-specific mortality affects life expectancy, Population Studies 40 (1986), 147–157, as cited by the first source.
