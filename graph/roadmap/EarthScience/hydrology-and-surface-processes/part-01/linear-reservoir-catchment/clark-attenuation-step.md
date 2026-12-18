# Attenuation step for Clark's unit hydrograph

In the standard Clark method, a time–area histogram sorts runoff by its travel time to the
outlet. The translated runoff enters a linear reservoir there. The routing step distinguishes
between the discharge carried into the next step and the mean discharge for this step.
For the continuous model, see [linear reservoir with variable inflow](linear-reservoir-with-variable-inflow.md).

**Definition.** Take a step of duration $\Delta t>0$ hours and a constant storage coefficient
$R$ in the HEC-HMS calibration range $0\le R\le 150$ hours. Let $I$ be the mean inflow
from the translation step and $O_0$ the discharge at the start, both real rates in the same
units. The **Clark attenuation step** returns the ending discharge $O_1$ and the interval
mean $\bar O$ given by

$$
C_A=\frac{\Delta t}{R+\Delta t/2},\qquad C_B=1-C_A,
\qquad O_1=C_A I+C_B O_0,\qquad \bar O=\frac{O_0+O_1}{2}.
$$

For inflows obtained by translating one unit depth of excess rainfall, it is $\bar O$ that
supplies the unit-hydrograph ordinate before truncation and volume adjustment.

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
