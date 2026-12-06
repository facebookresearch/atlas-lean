# Three-compartment mammillary model with an effect site

**Model.** A central compartment of volume $V_1$ exchanges drug with a fast peripheral compartment ($V_2$) and a slow peripheral compartment ($V_3$) through intercompartmental clearances $Q_2, Q_3$, and eliminates it with clearance $\mathrm{CL}$. With amounts $A_1, A_2, A_3 \ge 0$, concentrations $C_i = A_i/V_i$, and infusion rate $u(t) \ge 0$ into the central compartment,

$$\begin{aligned}
\dot A_1 &= u(t) - \mathrm{CL}\,C_1 - Q_2\,(C_1 - C_2) - Q_3\,(C_1 - C_3),\\
\dot A_2 &= Q_2\,(C_1 - C_2),\\
\dot A_3 &= Q_3\,(C_1 - C_3).
\end{aligned}$$

The effect-site concentration $C_e$ lags the plasma concentration $C_p = C_1$ through

$$\dot C_e = k_{e0}\,(C_p - C_e), \qquad k_{e0} > 0,$$

and the drug effect is a Hill function of $C_e$.

## Remarks

Sahinovic, Struys and Absalom give this model as "a diagram of a three-compartment PK and PD model" ("Compartmental Modelling", Fig. 2), among the "multicompartmental mammillary models" of propofol ("Adult Population"), with the rate constants $K_{10}, K_{12}, K_{13}, K_{21}, K_{31}$ of its parameter sets (Table 2), and the drug effect as a "sigmoidal $E_{\max}$ model" of the concentration in the effect site ("Pharmacodynamics (PD)", subsection "PD Modelling"). For propofol they state that "the hypnotic half-time plasma effect site equilibration time ($T_{1/2}k_{eo}$) is 2.5 min, independent of age, haemodynamic half-time plasma effect site equilibration time is 5 min in young patients, and up to 10 min in elderly patients" ("Pharmacodynamics (PD)", subsection "Cardiovascular System"), and describe target-controlled infusion pumps as "infusion pumps programmed to infuse a drug guided by a mathematical PK and PD model so as to achieve a predefined plasma or effect site drug concentration expeditiously" ("Methods of Drug Delivery").

## Expansion

In terms of microconstants $k_{10} = \mathrm{CL}/V_1$, $k_{12} = Q_2/V_1$, $k_{21} = Q_2/V_2$, $k_{13} = Q_3/V_1$, $k_{31} = Q_3/V_3$ the amounts satisfy $\dot A = M A + u\,e_1$ with a compartmental matrix $M$ whose columns sum to $-k_{10}, 0, 0$; such matrices are Metzler with strictly negative eigenvalues when $k_{10} > 0$ and the graph is connected, which gives (2) below. The effect compartment carries negligible mass, so it does not feed back on the plasma kinetics; its solution is the convolution of $C_p$ with $k_{e0}e^{-k_{e0}t}$. Propofol models differ in how $V_1, V_2, V_3, \mathrm{CL}, Q_2, Q_3$ scale with covariates (size, age, sex, comedication); see [allometric size scaling with sigmoid maturation](../allometric-scaling-of-pharmacokinetic-parameters/allometric-size-scaling-with-sigmoid-maturation.md).

The following is derived here, not stated in the source.

- (1) The system is linear with nonnegative off-diagonal coupling, so nonnegative inputs and initial amounts give nonnegative amounts, and $\frac{d}{dt}(A_1 + A_2 + A_3) = u - \mathrm{CL}\,C_1$. For an input continuous on $t \ge 0$ and given initial amounts, the equations have exactly one solution with derivatives at every $t \ge 0$; an infusion schedule with jumps, such as a piecewise-constant one, has no such solution and needs solutions in the Carathéodory sense.
- (2) For positive $V_1, V_2, V_3, Q_2, Q_3$ and $\mathrm{CL}$, after a bolus $D$, with zero input and initial amounts $(D, 0, 0)$, $C_p(t) = (D/V_1) \sum_{j=1}^{3} w_j e^{-\lambda_j t}$ with weights $w_j \ge 0$ summing to $1$ and $\lambda_1 > \lambda_2 > \lambda_3 > 0$ the negatives of the eigenvalues of the rate matrix. With $k_{21} = Q_2/V_2$ and $k_{31} = Q_3/V_3$, $\lambda_3 < \min(k_{21}, k_{31}) \le \lambda_2 \le \max(k_{21}, k_{31}) < \lambda_1$. If $k_{21} \ne k_{31}$, these inequalities are strict and every $w_j > 0$, giving the rapid distribution, slow distribution and terminal elimination phases; if $k_{21} = k_{31}$, then $\lambda_2 = k_{21}$ and $w_2 = 0$, and $C_p$ is bi-exponential.
- (3) For a constant plasma concentration, the gap between it and $C_e$ halves over each time $\ln 2/k_{e0}$, the plasma–effect-site equilibration half-time; for a constant positive plasma concentration and $C_e$ started at $0$, a longer half-time gives a lower effect-site concentration at every $t > 0$, which is what a slower equilibration means for the half-times above.
- (4) A plasma target $c$ with a continuous derivative is followed from the initial amounts $(V_1 c(0), A_2(0), A_3(0))$ by exactly one input, $u = V_1 c' + \mathrm{CL}\, c + Q_2 (c - C_2) + Q_3 (c - C_3)$, where $C_2$ and $C_3$ solve $C_j' = (Q_j/V_j)(c - C_j)$ from $A_j(0)/V_j$. An effect-site target $e$ goes through the plasma target $e + e'/k_{e0}$, which needs two derivatives of $e$, the initial central amount $V_1 (e(0) + e'(0)/k_{e0})$ and the initial effect-site concentration $C_e(0) = e(0)$. As the model has $u \ge 0$, a target is followed by an infusion exactly when the computed rate is nonnegative.

Statement prerequisites:

- [Effect-compartment concentration](../pharmacodynamic-response-models/effect-conc.md)
- [Baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md)

## Sources

- M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, "Clinical pharmacokinetics and pharmacodynamics of propofol", Clinical Pharmacokinetics 57 (2018), 1539–1558: section "Compartmental Modelling" with Fig. 2 (three-compartment PK/PD model), subsection "Adult Population" and Table 2 (model parameters); section "Pharmacodynamics (PD)", subsections "PD Modelling" (sigmoidal $E_{\max}$ model) and "Cardiovascular System" (plasma–effect-site equilibration half-times); section "Methods of Drug Delivery" (target-controlled infusion), <https://doi.org/10.1007/s40262-018-0672-3> (PMC6267518).
