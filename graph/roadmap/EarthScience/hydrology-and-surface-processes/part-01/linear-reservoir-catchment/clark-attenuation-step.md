# Attenuation step for Clark's unit hydrograph

The HEC-HMS manual describes two stages. Its time–area histogram accounts for travel
to the outlet. A linear reservoir then attenuates the arriving runoff (Clark model,
introduction and text preceding equations (1) and (2)). For the continuous model, see
[linear reservoir with variable inflow](linear-reservoir-with-variable-inflow.md).

**Definition.** We use the finite-difference step in the manual's Clark model,
equations (2)–(6). Let $\Delta t>0$ be the step duration and $R\ge 0$ a fixed coefficient
in the same time unit. Storage $S$ and outflow $O$ are related by $S=RO$, with $R=0$
denoting zero storage. Take the mean translated inflow $I\ge 0$ and the starting
outflow iterate $O_0$ in a common discharge unit. Define the **Clark attenuation step**
to return the endpoint $O_1$ and the interval mean $\bar O$ using coefficients $C_A,C_B$:

$$
C_A=\frac{\Delta t}{R+\Delta t/2},\qquad C_B=1-C_A,
\qquad O_1=C_A I+C_B O_0,\qquad \bar O=\frac{O_0+O_1}{2}.
$$

Here $O_0$, $O_1$ and $\bar O$ are signed real values. For the unit response, take
excess rainfall delivering unit depth instantaneously across the catchment. We start
at $O_0=0$ and carry each endpoint into the next step. We call the unadjusted mean
$\bar O$ the **raw ordinate** and impose no sign restriction on it.

## Remarks

The source's claims beyond the statement above. The manual identifies the successive
means for unit input as hydrograph ordinates. It describes HEC-HMS truncating the
series and adjusting the ordinates so the runoff has unit depth (Clark model, paragraph
following (6)). Its calibration table gives $0$ and $150$ hours as the search limits
for $R$ (the HEC-HMS page Constraints on the Search, revision 2, Table 29).

## Depends on

None.

## Proof depends on

None.

## Sources

- US Army Corps of Engineers, Hydrologic Engineering Center, *HEC-HMS Technical Reference Manual*,
  [Clark Unit Hydrograph Model](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/clark-unit-hydrograph-model),
  revision 37, introduction, “Basic Concepts and Equations”, text preceding (1), equations
  (2)–(6) and the paragraph after (6), and “Required Parameters”.
- US Army Corps of Engineers, Hydrologic Engineering Center, *HEC-HMS Technical Reference Manual*,
  [Constraints on the Search](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/optimization/constraints-on-the-search),
  revision 2, Table 29, Clark storage coefficient.
- C. Yoo, H. P. Doan, C. Jun and W. Na,
  [*Hillslope Contribution to the Clark Instantaneous Unit Hydrograph: Application to the Seolmacheon Basin, Korea*](https://www.mdpi.com/2073-4441/13/12/1707),
  *Water* 13 (2021), article 1707, §2.2, equations (8)–(9) and their introductory text,
  for the time–area input and continuous reservoir law in an elliptical basin, not the
  numerical update.
