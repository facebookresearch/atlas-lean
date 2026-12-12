# Levy's law of linear decline of pharmacologic effect

Levy showed that when drug concentration declines monoexponentially and effect is linear in log concentration, effect falls linearly in time at rate $km/\ln10$ while in that range, and the time to fall to a threshold grows linearly with log dose.

Let plasma concentration be $C(t)=C_0e^{-kt}$ with $k>0$ and $C_0=\beta D$ for dose $D>0$ and constant $\beta>0$, and let the effect equilibrate rapidly with plasma and satisfy $E=m\log_{10}C+e$ with $m>0$ whenever $C\in[C_{lo},C_{hi}]$, $0<C_{lo}<C_{hi}$. Fix a threshold concentration $C_{th}\in[C_{lo},C_{hi}]$ and consider doses with $C_0>C_{th}$.

**Theorem (Levy, 1966).** Under the hypotheses above, on every time interval during which $C(t)\in[C_{lo},C_{hi}]$, and for any reference time $t_0$ in it,

$$
E(t)=E(t_0)-\frac{k\,m}{\ln10}\,(t-t_0) .
$$

The time at which $C$ reaches $C_{th}$ is $t_d=\frac1k\ln\frac{\beta D}{C_{th}}$, a linear function of $\log_{10}D$ with slope $\ln10/k$ per decade of dose.

## Depends on

None.

## Proof depends on

- [Baseline-plus-increment Hill response](../../pharmacodynamic-response-models/response.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Monoexponential decline of plasma concentration with first-order elimination
2. Log-linear segment of the concentration-effect relation on an explicit concentration interval
3. Linear decline of effect on the time interval spent in that segment, and the threshold-crossing time as a linear function of log dose on the admissible dose range

## Sources

- [G. Levy, *Kinetics of pharmacologic effects*, Clin. Pharmacol. Ther. 7 (1966), 362-372](https://doi.org/10.1002/cpt196673362)
