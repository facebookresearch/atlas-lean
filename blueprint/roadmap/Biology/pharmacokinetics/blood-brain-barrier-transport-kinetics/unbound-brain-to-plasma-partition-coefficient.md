# Unbound brain-to-plasma partition coefficient

The concentration ratio used for the unbound brain-to-plasma partition coefficient compares free drug in the brain extravascular space with free drug in brain-capillary plasma. The source evaluates this ratio at steady state in its compartment model.

Let $L_F>0$ be the free drug concentration in brain-capillary plasma and $L_M\geq 0$ the free drug concentration in the brain extravascular space, expressed in the same concentration units. The model treats interstitial and intracellular water as one extravascular pool. Define the dimensionless coefficient

$$K_{p,uu}=\frac{L_M}{L_F}.$$

Here $L_F$ is the free concentration in the capillary compartment in vivo. It is not the total plasma concentration or, in general, the free concentration measured by equilibrium dialysis in vitro. The coefficient is defined on the stated domain $L_F>0$; no value at zero plasma concentration is specified.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Steady-state free-drug partition law](steady-state-free-drug-partition-law.md) relates this coefficient to transport and metabolism in the compartment model.
- [Intravenous influx PS estimator](intravenous-influx-ps-estimator.md) uses concentration-time and vascular-marker measurements, rather than a steady-state concentration ratio.

## Sources

- W. M. Pardridge, "A historical review of brain drug delivery", *Pharmaceutics* 14(6) (2022) 1283, Section 11.1, Figure 19 and Equation (3), <https://doi.org/10.3390/pharmaceutics14061283> (PMC9229021).
