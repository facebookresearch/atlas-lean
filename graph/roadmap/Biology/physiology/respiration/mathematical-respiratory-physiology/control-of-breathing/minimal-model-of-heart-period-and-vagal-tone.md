# Minimal model of heart period and vagal tone

On a time domain $I \subseteq \mathbb{R}$, the heart-beat period $T_L$ and the integrated cardiac vagal signal $C_{VN}$ are continuous on $I$, $T_L > 0$ on $I$, and at every interior point of $I$ at which $A$ is continuous they are differentiable and satisfy

$$\frac{dT_L}{dt} = -S_1\,(T_L - T_{L0}) + c_0\, C_{VN} - S_M ,$$

$$\frac{dC_{VN}}{dt} = -S_2\,(C_{VN} - C_{VN0}) - c_1 A + c_2\,(k_2 - V_A) + c_3\, G(qA)\, B_R(T_L),$$

where $T_{L0}$ is the intrinsic heart period, $S_M$ a constant sympathetic drive, $C_{VN0}$ the central vagal activity in
the absence of other inputs, $A(t)$ the central respiratory rhythm-generating signal (a square wave), $V_A(t)$ the lung
volume and $q(t)$ the airflow, and $S_1, S_2, c_0, c_1, c_2, c_3, k_2$ are constants. The respiratory gating function is

$$G(qA) = \frac{1}{1 + e^{a\, qA}}$$

with a constant $a$, and the baroreflex input $B_R$ is either the sigmoid

$$B_R(T_L) = \frac{1}{1 + \exp\bigl(\gamma\,(V_c R_s / T_L - \delta)\bigr)} - k_3$$

or the source's linearization of it about $T_L = V_c R_s / \delta$,

$$B_R(T_L) = \frac{\gamma \delta^2}{4}\left(\frac{T_L}{V_c R_s} - \frac{1}{\delta}\right),$$

where the mean arterial pressure is $V_c R_s / T_L$, with constant stroke volume $V_c > 0$ and systemic resistance
$R_s > 0$, $\delta > 0$ is the ideal mean arterial pressure, $\gamma$ is a constant, $k_3 = 1/2$ (the source's value, chosen so
that $B_R = 0$ when the mean arterial pressure is normal), and the model is stated for
$T_L > 0$ (the positivity of $V_c$, $R_s$, $\delta$ and $T_L$ is not a statement of the source). The inputs $A$, $V_A$ and $q$ are given functions of time; $A$ takes two distinct levels with a positive period, each level held for a positive time, and its phase, duty cycle and levels are free.

## Remarks

The source's claims beyond the statement above. "The two differential equations (1) & (2) are coupled to a model of the lungs (also referred to in Figure 1) which is based on [68] and is described for convenience in Appendix A. The differential equations of the lung and heart-rate models are solved together: lung volume from the lung model acts as input to the heart rate model and the heart beat period from the heart rate model serves as input in the lung model. An important point to note is that respiration is in open-loop" (Ben-Tal, Shamailov and Paton 2014, Section 3).

## Sources

- A. Ben-Tal, S. S. Shamailov and J. F. Paton, "Central regulation of heart rate and the appearance of respiratory sinus arrhythmia: New insights from mathematical modeling", *Mathematical Biosciences* 255 (2014), 71–82, <https://doi.org/10.1016/j.mbs.2014.06.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC4146737/>); section and equation numbers are those of that manuscript: Section 3, "Model Assumptions and Description", Equations (1)–(5) (heart-period and vagal-tone equations, gating function, sigmoidal baroreflex (4) and its linearized version (5) "found by linearizing Equation 4 around $T_L = V_c R_s/\delta$", coupling to the lung model of the cited earlier work with breathing in open loop) and Table 3 ($k_3 = 0.5$, "ensures $B_R = 0$ when MAP is normal").
