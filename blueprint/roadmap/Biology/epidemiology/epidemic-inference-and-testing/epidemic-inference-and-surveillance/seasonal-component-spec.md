# Amplitudes, annual peak and periodicity ratio of a seasonal component

Let
$\omega \ne 0$ and let $b, c, d, e$ be real, with $A_1 = \sqrt{b^2 + c^2}$,
$A_2 = \sqrt{d^2 + e^2}$, $\varphi_1 = \arg(b + ci)$ and $\varphi_2 = \arg(d + ei)$, which are
$\operatorname{atan2}(c, b)$ and $\operatorname{atan2}(e, d)$, and let
$\rho = A_2/(A_1 + A_2)$, with the convention $x/0 = 0$, so that $\rho = 0$ when
$A_1 = A_2 = 0$. Then:

1. for every $t$, the seasonal component `Real.seasonalComponent ω b c d e t` equals
   $A_1\cos(\omega t - \varphi_1) + A_2\cos(2\omega t - \varphi_2)$;
2. the annual harmonic $t \mapsto b\cos(\omega t) + c\sin(\omega t)$ takes exactly the values
   in $[-A_1, A_1]$, and the semi-annual harmonic $t \mapsto d\cos(2\omega t) + e\sin(2\omega t)$
   exactly the values in $[-A_2, A_2]$: $A_1$ and $A_2$ are their amplitudes;
3. for every real $m$ and every $k > 0$, the relative amplitudes $A_1/m$ and $A_2/m$ do not
   change when $b, c, d, e$ and $m$ are all multiplied by $k$, as when the series is rescaled
   and $m = \bar y$ is its mean;
4. if $b \ne 0$ or $c \ne 0$, the annual harmonic takes its maximum $A_1$ exactly at the $t$
   with $t \equiv \varphi_1/\omega \pmod{2\pi/\omega}$;
5. $0 \le \rho \le 1$;
6. if $d = e = 0$ (a purely annual pattern), then $\rho = 0$;
7. if $d \ne 0$ or $e \ne 0$, then $1 - A_1/A_2 \le \rho$, so $\rho$ is within $A_1/A_2$
   of $1$ and is near $1$ when the semi-annual amplitude dominates;
8. if $b = c = 0$, and $d \ne 0$ or $e \ne 0$ (a purely semi-annual pattern), then
   $\rho = 1$, and the seasonal component takes its maximum $A_2$ exactly at the $t$ with
   $t \equiv \varphi_2/(2\omega) \pmod{\pi/\omega}$, which lie $\pi/\omega$ apart, half the
   annual period $2\pi/\omega$: two peaks in each period.

The coefficients are arbitrary, in particular the least-squares estimates. (Yu, Alonso, Feng,
Tan, Shu, Yang and Viboud, *PLoS Medicine* 10(11) (2013), e1001552, Methods; the relative
amplitudes after Alonso, Viboud, Simonsen, Hirano, Daufenbach and Miller, *American Journal of
Epidemiology* 165(12) (2007), 1434–1442.)
