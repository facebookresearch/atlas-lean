# Dornbusch's exchange-rate overshooting theorem

With sticky goods prices and perfect foresight, a monetary expansion makes the exchange rate jump past its new long-run level. Precisely, in the [Dornbusch sticky-price model](dornbusch-sticky-price-model.md) with perfect-foresight expectations, let the economy be at its old long-run equilibrium $(\bar p_{\mathrm{old}},\bar e_{\mathrm{old}})$, so that $p(0)=\bar p_{\mathrm{old}}$, when at time $0$ the money supply rises by $dm\gt 0$, unanticipated and permanent, with $y$, $r^*$, and $u$ fixed. Then:

1. the long-run price level and exchange rate rise in proportion, $\bar p_{\mathrm{new}}-\bar p_{\mathrm{old}}=\bar e_{\mathrm{new}}-\bar e_{\mathrm{old}}=dm$;
2. on impact, with $p$ predetermined at $p(0)=\bar p_{\mathrm{old}}$, the domestic interest rate falls by $dm/\lambda$ and the exchange rate jumps to $e(0^+)$ with

    $$\frac{e(0^+)-\bar e_{\mathrm{old}}}{dm}=1+\frac{1}{\lambda\tilde\theta}\gt 1,\qquad\tilde\theta=\frac{\pi}{2}\Big(\delta+\frac{\sigma}{\lambda}\Big)+\sqrt{\frac{\pi^2}{4}\Big(\delta+\frac{\sigma}{\lambda}\Big)^2+\frac{\pi\delta}{\lambda}},$$

    so $e(0^+)\gt\bar e_{\mathrm{new}}$;
3. afterwards the price level rises toward $\bar p_{\mathrm{new}}$ and the exchange rate appreciates toward $\bar e_{\mathrm{new}}$, both at rate $\tilde\theta$:

    $$p(t)=\bar p_{\mathrm{new}}-dm\,e^{-\tilde\theta t},\qquad e(t)=\bar e_{\mathrm{new}}+\frac{dm}{\lambda\tilde\theta}\,e^{-\tilde\theta t}\qquad(t\gt 0).$$

## Depends on

- [Dornbusch sticky-price model](dornbusch-sticky-price-model.md)

## Expansion

1. **Long run.** With $r=r^*$ the money market gives $\bar p=m+\lambda r^*-\phi y$, and $\dot p=0$ gives $\bar e=\bar p+\big(\sigma r^*-u-(\gamma-1)y\big)/\delta$, so $\bar p_{\mathrm{new}}-\bar p_{\mathrm{old}}=\bar e_{\mathrm{new}}-\bar e_{\mathrm{old}}=dm$.
2. **Asset-market line.** After the shock, combining the money market, interest parity, and expectations with the new long-run money market gives

    $$e-\bar e_{\mathrm{new}}=-\frac{1}{\lambda\theta}(p-\bar p_{\mathrm{new}}),\qquad r-r^*=\frac{p-\bar p_{\mathrm{new}}}{\lambda}.$$

3. **Price dynamics.** Subtracting the long-run condition from the price equation and substituting step 2 gives $\dot p=-\nu(\theta)(p-\bar p_{\mathrm{new}})$ with $\nu(\theta)=\pi\big(\frac{\delta}{\lambda\theta}+\delta+\frac{\sigma}{\lambda}\big)$, and then $\dot e=-\nu(\theta)(e-\bar e_{\mathrm{new}})$.
4. **Perfect foresight.** Expectations are consistent exactly when $\theta=\nu(\theta)$, that is $\theta^2-\pi\big(\delta+\frac{\sigma}{\lambda}\big)\theta-\frac{\pi\delta}{\lambda}=0$, whose unique positive root is $\tilde\theta$.
5. **Initial condition.** The price level is predetermined, so just after the shock it still equals its old steady-state value, and by step 1

    $$p(0)-\bar p_{\mathrm{new}}=\bar p_{\mathrm{old}}-\bar p_{\mathrm{new}}=-dm\lt 0.$$

    This sign drives everything that follows; a price level that started above $\bar p_{\mathrm{new}}$ would reverse the directions below.
6. **Impact.** Step 2 at $p=p(0)$ gives $e(0^+)-\bar e_{\mathrm{new}}=\frac{dm}{\lambda\tilde\theta}\gt 0$ and $r(0^+)-r^*=-\frac{dm}{\lambda}$. Adding $\bar e_{\mathrm{new}}-\bar e_{\mathrm{old}}=dm$ gives $e(0^+)-\bar e_{\mathrm{old}}=\big(1+\frac{1}{\lambda\tilde\theta}\big)dm$.
7. **Adjustment.** Solving step 3 with $\nu(\tilde\theta)=\tilde\theta$ from $p(0)$ gives $p(t)-\bar p_{\mathrm{new}}=-dm\,e^{-\tilde\theta t}$, which is negative and shrinks to $0$, so $p$ rises to $\bar p_{\mathrm{new}}$. Step 2 then gives $e(t)-\bar e_{\mathrm{new}}=\frac{dm}{\lambda\tilde\theta}e^{-\tilde\theta t}$, which is positive and decreasing, so $e$ falls to $\bar e_{\mathrm{new}}$: the currency appreciates throughout the adjustment.

## Sources

- Rudiger Dornbusch, *Expectations and Exchange Rate Dynamics*, *Journal of Political Economy* 84(6):1161–1176, 1976, [doi:10.1086/260506](https://doi.org/10.1086/260506), Section III (the perfect-foresight rate, equations (14)–(15), p. 1167) and Section IV: the economy starts in full long-run equilibrium at point A of Fig. 2, and the monetary expansion moves it on impact to the short-run equilibrium B (p. 1168); Fig. 2 and the impact effect, equation (16) (p. 1169); and equation (17) and the adjustment from B to C, with rising prices and an appreciating exchange rate (pp. 1170–1171).
