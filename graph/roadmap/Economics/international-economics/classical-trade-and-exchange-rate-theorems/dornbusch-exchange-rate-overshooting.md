# Dornbusch's Exchange-Rate Overshooting Theorem

With sticky goods prices and perfect foresight, a monetary expansion makes the exchange rate jump past its new long-run level.

## Statement

In the [sticky-price monetary model](heckscher-ohlin-and-open-macro-models.md) with perfect-foresight expectations, consider an unanticipated permanent increase $dm\gt 0$ of the money supply, with $y$, $r^*$, and $u$ fixed. The long-run price level and exchange rate rise in proportion, $d\bar p=d\bar e=dm$, while on impact, with $p$ predetermined, the domestic interest rate falls by $dm/\lambda$ and

$$\frac{de}{dm}=1+\frac{1}{\lambda\tilde\theta}\gt 1,\qquad\tilde\theta=\frac{\pi}{2}\Big(\delta+\frac{\sigma}{\lambda}\Big)+\sqrt{\frac{\pi^2}{4}\Big(\delta+\frac{\sigma}{\lambda}\Big)^2+\frac{\pi\delta}{\lambda}}.$$

Afterwards $e$ appreciates toward $\bar e$ at rate $\tilde\theta$ while $p$ rises toward $\bar p$.

## Depends on

- [Heckscher–Ohlin and Open-Economy Macro Models](heckscher-ohlin-and-open-macro-models.md)

## Proof depends on

- [Heckscher–Ohlin and Open-Economy Macro Models](heckscher-ohlin-and-open-macro-models.md)

## Expansion

1. **Long run.** With $r=r^*$ the money market gives $\bar p=m+\lambda r^*-\phi y$, and $\dot p=0$ gives $\bar e=\bar p+\big(\sigma r^*-u-(\gamma-1)y\big)/\delta$, so $d\bar p=d\bar e=dm$.
2. **Asset-market line.** Combining the money market, interest parity, and expectations with the long-run money market gives

    $$e-\bar e=-\frac{1}{\lambda\theta}(p-\bar p),\qquad r-r^*=\frac{p-\bar p}{\lambda}.$$

3. **Price dynamics.** Subtracting the long-run condition from the price equation and substituting step 2 gives $\dot p=-\nu(\theta)(p-\bar p)$ with $\nu(\theta)=\pi\big(\frac{\delta}{\lambda\theta}+\delta+\frac{\sigma}{\lambda}\big)$, and then $\dot e=-\nu(\theta)(e-\bar e)$.
4. **Perfect foresight.** Expectations are consistent exactly when $\theta=\nu(\theta)$, that is $\theta^2-\pi\big(\delta+\frac{\sigma}{\lambda}\big)\theta-\frac{\pi\delta}{\lambda}=0$, whose unique positive root is $\tilde\theta$.
5. **Impact.** With $dp=0$, step 2 gives $de=d\bar e+\frac{1}{\lambda\tilde\theta}d\bar p=\big(1+\frac{1}{\lambda\tilde\theta}\big)dm$, and the money market gives $dr=-dm/\lambda$.

## Sources

- Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", *Journal of Political Economy* 84(6):1161–1176, 1976, [doi:10.1086/260506](https://doi.org/10.1086/260506).
