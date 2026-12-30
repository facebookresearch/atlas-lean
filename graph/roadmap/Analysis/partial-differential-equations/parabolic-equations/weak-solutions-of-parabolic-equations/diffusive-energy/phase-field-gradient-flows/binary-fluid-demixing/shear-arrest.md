# Directional lengths and arrest under shear

When shear stretches domains, a size measurement in just one direction can miss continuing growth in another.

**Definition.** Impose simple shear on a [bicontinuous mixture](bicontinuous-coarsening.md) in three dimensions. In Cartesian coordinates $(x,y,z)$ the macroscopic velocity is $(y/t_s,0,0)$, where $t_s>0$ is the reciprocal of the shear rate. The axes thus distinguish flow, gradient and vorticity.

Use the sample $\Omega$ and time-dependent interface $\Gamma(t)$ of the bicontinuous model. Write $\mathcal H^j$ for Hausdorff measure with Euclidean normalisation. For each $i\in\{x,y,z\}$ fix an offset $a_i\in\mathbb R$ and keep the sampling plane $P_i=\{r\in\mathbb R^3:r_i=a_i\}$ fixed in time. Choose it so the section area $A_i=\mathcal H^2(P_i\cap\Omega)$ is positive and finite. Let $\ell_i(t)=\mathcal H^1(P_i\cap\Gamma(t))$ be the trace length, assumed finite. Define the directional observable by

$$
L_i(t)=\begin{cases}
A_i/\ell_i(t),&\ell_i(t)>0,\\
+\infty,&\ell_i(t)=0.
\end{cases}
$$

A section missing the interface therefore supplies no finite size. On a driven time interval $I$, let $Y(t)=(L_x(t),L_y(t),L_z(t))$ for $t\in I$ be measurable random vectors on a common probability space, with values in $(0,+\infty]^3$. For full arrest require a stationary regime: for every finite list $t_1,\ldots,t_n\in I$ the law of $(Y(t_1),\ldots,Y(t_n))$ is unchanged if each time is shifted by the same amount while remaining in $I$. At each such time all three entries must be finite almost surely. Individual observations need not be constant. To compare shear rates use the reduced lengths $L_i(t)/L_0$ and shear time $t_s/t_0$, with $L_0,t_0$ the hydrodynamic units for the unsheared liquid.

## Remarks

The source's claims beyond the statement above. In the accepted manuscript Cates and Tjhung ask what happens if the three lengths scale alike and shear cuts off growth at age $t_s$. With that hypothesis the viscous balance predicts sizes in units of $L_0$ of order $t_s/t_0$; the inertial balance predicts order $(t_s/t_0)^{2/3}$ (§6, p. 16, (6.1) and the discussion following it). They report distorted domains and three-dimensional simulations consistent with the latter exponent along all three axes over the range studied. In two dimensions the fitted exponents differed by direction, and simulations dropping inertia suggested continued growth. The authors therefore consider a balance involving viscosity, inertia and capillarity together, rather than inferring arrest from shear alone (§6, p. 17, final two paragraphs).

## Depends on

- [Bicontinuity and the hydrodynamic units](bicontinuous-coarsening.md)
- [Hausdorff measure from diameter covers](../../../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean normalisation of Hausdorff measure](../../../../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md)
- [Law of the observations as a pushforward](../../../../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)

## Proof depends on

None.

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §6, p. 16, the shear geometry, section measurements and arrest criterion before (6.1); pp. 16–17 for the conditional predictions and numerical evidence. Fixed offsets, normalised measures, the zero-trace convention and the interpretation of stationarity in law specify the measurement protocol here.
