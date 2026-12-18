# Hadley cell edges from the 500 hPa streamfunction

Lu, Vecchi and Reichler locate the Hadley cell edge in each hemisphere by searching poleward from the strongest overturning at $500$ hPa.

Let $\Psi_{500}:[-\pi/2,\pi/2]\to\mathbb R$ be the annual mean mass streamfunction at that pressure, with latitude $\varphi$ measured in radians. It is obtained by integrating the zonally averaged, density-weighted meridional wind downward from the model top. Take northern latitudes as positive. Given a maximizer $\varphi_{*,N}$ of $|\Psi_{500}|$ in the northern hemisphere and a maximizer $\varphi_{*,S}$ in the southern hemisphere, the **streamfunction edge** in each case is the first zero strictly poleward of the chosen maximizer:

$$
\begin{aligned}
\varphi_N &= \min\{\varphi\in(\varphi_{*,N},\pi/2]:\Psi_{500}(\varphi)=0\},\\
\varphi_S &= \max\{\varphi\in[-\pi/2,\varphi_{*,S}):\Psi_{500}(\varphi)=0\}.
\end{aligned}
$$

The diagnostic presupposes that the indicated extrema exist. The angular span of the two cells together is $\varphi_N-\varphi_S$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Comparing 2081–2100 with 2001–2020 in the A2 greenhouse-gas scenario, Lu, Vecchi and Reichler found that the simulated circulation widened and weakened (§2, paragraph 6, p. 1; §5, paragraph 17, p. 4). Across models, widening tracked changes in extratropical tropopause height more closely than changes in tropical tropopause height (§4, paragraphs 14–15, p. 3; Fig. 3, p. 4).

## Sources

- J. Lu, G. A. Vecchi and T. Reichler, [*Expansion of the Hadley cell under global warming*](https://www.gfdl.noaa.gov/bibliography/related_files/jlu0701.pdf), Geophysical Research Letters 34 (2007), L06805, §2, paragraphs 6–7, pp. 1–2, and §4, paragraph 14, p. 3, for the diagnostic; §§4–5, paragraphs 14–15 and 17, Fig. 3, pp. 3–4.
