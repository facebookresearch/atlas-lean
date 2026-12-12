# Angrist-Imbens-Rubin bias of IV under exclusion and monotonicity violations

Angrist, Imbens and Rubin decomposed the Wald instrumental-variables estimand into the complier average causal effect plus explicit bias terms from direct instrument effects on always-takers and never-takers and from defiers, each scaled by the inverse of the first stage.

**Setting.** The potential-outcomes framework with a binary instrument, keeping independence but dropping monotonicity and allowing exclusion to fail for always-takers and never-takers. Shares of compliers, always-takers, never-takers and defiers are $\pi_c,\pi_a,\pi_n,\pi_{df}$. Exclusion is kept for compliers and defiers, with effects $\tau_c=\mathbb{E}[Y(1)-Y(0)\mid c]$ and $\tau_{df}=\mathbb{E}[Y(1)-Y(0)\mid df]$; direct effects are $\delta_a=\mathbb{E}[Y(1,1)-Y(1,0)\mid a]$ and $\delta_n=\mathbb{E}[Y(0,1)-Y(0,0)\mid n]$. Assume the vector of all $Y(d,z)$ and $D(z)$ is independent of $Z$. Outcomes are integrable, $\pi_c>0$, and the first stage $\pi_c-\pi_{df}$ is nonzero. Products of a type share and its conditional effect are defined to be zero for types of zero probability.

**Theorem (Angrist, Imbens and Rubin 1996).** The Wald estimand satisfies

$$
\beta_{\mathrm{IV}}=\frac{\mathbb{E}[Y\mid Z=1]-\mathbb{E}[Y\mid Z=0]}{\mathbb{E}[D\mid Z=1]-\mathbb{E}[D\mid Z=0]}=\tau_c+\frac{\pi_a\delta_a+\pi_n\delta_n}{\pi_c-\pi_{df}}+\frac{\pi_{df}(\tau_c-\tau_{df})}{\pi_c-\pi_{df}}.
$$

Under monotonicity ($\pi_{df}=0$) only the exclusion term remains, and with exclusion also holding $\beta_{\mathrm{IV}}=\tau_c$. Both bias terms grow as the first stage weakens.

**Proof.** By independence the numerator is $\mathbb{E}[Y(D(1),1)-Y(D(0),0)]=\pi_c\tau_c-\pi_{df}\tau_{df}+\pi_a\delta_a+\pi_n\delta_n$, and the denominator is $\pi_c-\pi_{df}$; rearranging gives the display. The local average treatment effect theorem is the special case with no violations.

## Depends on

- [Potential outcomes with a binary instrument and compliance types](potential-outcomes-binary-instrument.md)

## Proof depends on

None.

## Sources

- [J. D. Angrist, G. W. Imbens and D. B. Rubin, Identification of Causal Effects Using Instrumental Variables, Journal of the American Statistical Association 91 (1996), 444-455](https://doi.org/10.1080/01621459.1996.10476902)
