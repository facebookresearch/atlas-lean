# Three-compartment mammillary model with an effect site

**Model.** A central compartment of volume $V_1$ exchanges drug with a fast peripheral compartment ($V_2$) and a slow peripheral compartment ($V_3$) through intercompartmental clearances $Q_2, Q_3$, and eliminates it with clearance $\mathrm{CL}$; the volumes are positive, and no sign is imposed on the clearances. At every time $t \ge 0$, with derivatives taken within $t \ge 0$ (one-sided at $t = 0$), the amounts $A_1, A_2, A_3 \ge 0$, with concentrations $C_i = A_i/V_i$ and infusion rate $u(t) \ge 0$ into the central compartment, satisfy

$$\begin{aligned}
\dot A_1 &= u(t) - \mathrm{CL}\,C_1 - Q_2\,(C_1 - C_2) - Q_3\,(C_1 - C_3),\\
\dot A_2 &= Q_2\,(C_1 - C_2),\\
\dot A_3 &= Q_3\,(C_1 - C_3).
\end{aligned}$$

The plasma concentration is $C_p = C_1$. The effect-site concentration $C_e$ is the [effect-compartment concentration](../../pharmacodynamics/pharmacodynamic-response-models/effect-conc.md) driven by $C_p$, with lag rate $k_{e0} > 0$ and initial value $C_{e0} \ge 0$; it lags the plasma concentration through

$$\dot C_e = k_{e0}\,(C_p - C_e).$$

The drug effect $E(t)$ is the [baseline-plus-increment Hill response](../../pharmacodynamics/pharmacodynamic-response-models/response.md) at $C_e(t)$, with baseline $E_0$, increment $E_{\max}$ of either sign, half-saturation $K > 0$ and Hill exponent $h > 0$. The page assumes $t \ge 0$, positive volumes, $C_{e0} \ge 0$, $K > 0$ and $h > 0$.

## Remarks

The source's claims beyond the statement above. Sahinovic, Struys and Absalom give this model as "a diagram of a three-compartment PK and PD model" ("Compartmental Modelling", Fig. 2), among the "multicompartmental mammillary models" of propofol ("Adult Population"), with the rate constants $K_{10}, K_{12}, K_{13}, K_{21}, K_{31}$ of its parameter sets (Table 2), and the drug effect as a "sigmoidal $E_{\max}$ model" of the concentration in the effect site ("Pharmacodynamics (PD)", subsection "PD Modelling"). For propofol they state that "the hypnotic half-time plasma effect site equilibration time ($T_{1/2}k_{eo}$) is 2.5 min, independent of age, haemodynamic half-time plasma effect site equilibration time is 5 min in young patients, and up to 10 min in elderly patients" ("Pharmacodynamics (PD)", subsection "Cardiovascular System"), and describe target-controlled infusion pumps as "infusion pumps programmed to infuse a drug guided by a mathematical PK and PD model so as to achieve a predefined plasma or effect site drug concentration expeditiously" ("Methods of Drug Delivery").

## Expansion

Consequences of this model are proved in [the three-compartment effect-site theorem](three-compartment-effect-site.md).

## Sources

- M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, "Clinical pharmacokinetics and pharmacodynamics of propofol", Clinical Pharmacokinetics 57 (2018), 1539–1558: section "Compartmental Modelling" with Fig. 2 (three-compartment PK/PD model), subsection "Adult Population" and Table 2 (model parameters); section "Pharmacodynamics (PD)", subsections "PD Modelling" (sigmoidal $E_{\max}$ model) and "Cardiovascular System" (plasma–effect-site equilibration half-times); section "Methods of Drug Delivery" (target-controlled infusion), <https://doi.org/10.1007/s40262-018-0672-3> (PMC6267518).
