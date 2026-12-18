# Attenuation step for Clark's unit hydrograph

In the standard Clark method, a time–area histogram sorts runoff by its travel time to the
outlet. The translated runoff enters a linear reservoir there. The routing step distinguishes
between the discharge carried into the next step and the mean discharge for this step.
For the continuous model, see [linear reservoir with variable inflow](linear-reservoir-with-variable-inflow.md).

**Definition.** Let $\Delta t>0$ be the duration of a step. The fixed coefficient $R\ge 0$
has the same time unit and relates storage $S$ to outflow $O$ by $S=RO$; $R=0$ denotes
zero storage. Let $I\ge 0$ be the mean translated inflow during the step and $O_0$ the
starting outflow iterate. Both are real rates in a common unit. The **Clark attenuation
step** is the finite-difference update with coefficients $C_A,C_B$ below. Both outputs,
the endpoint $O_1$ and the interval mean $\bar O$, are signed numerical values:

$$
C_A=\frac{\Delta t}{R+\Delta t/2},\qquad C_B=1-C_A,
\qquad O_1=C_A I+C_B O_0,\qquad \bar O=\frac{O_0+O_1}{2}.
$$

For the unit-response calculation, take as input an instantaneous pulse of excess rainfall
of unit depth across the catchment. With zero initial response ($O_0=0$ on the first step),
route the translated inflows successively, using each $O_1$ as the next $O_0$. In this
calculation $\bar O$ is the raw unit-hydrograph ordinate. This ordinate is signed, not
constrained to be nonnegative, before HEC-HMS truncates the series and adjusts its volume.

## Remarks

The source's claims beyond the statement above. HEC-HMS limits its calibration search
for $R$ to the interval from $0$ to $150$ hours (Table 29, “Constraints on the Search”).

## Depends on

None.

## Proof depends on

None.

## Sources

- US Army Corps of Engineers, Hydrologic Engineering Center, *HEC-HMS Technical Reference Manual*,
  [Clark Unit Hydrograph Model](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/clark-unit-hydrograph-model),
  page 19695431, revision 37, introduction, “Basic Concepts and Equations”, equations (2)–(6)
  and the paragraph after (6), and “Required Parameters”.
- US Army Corps of Engineers, Hydrologic Engineering Center, *HEC-HMS Technical Reference Manual*,
  [Constraints on the Search](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/optimization/constraints-on-the-search),
  page 19695590, revision 2, Table 29, Clark storage coefficient.
