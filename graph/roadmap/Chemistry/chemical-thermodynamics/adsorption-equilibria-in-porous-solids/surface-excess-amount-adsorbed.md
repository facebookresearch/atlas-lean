# Surface excess amount adsorbed

The surface excess amount is the gas introduced minus the gas a homogeneous gas phase would hold up to the Gibbs dividing surface; adding $c^gV^a$ gives the amount adsorbed.

Let $n$ be the total amount of adsorptive introduced into a closed adsorption system, and let a Gibbs dividing surface
bound a volume $V^g$ filled by the homogeneous gas phase at concentration $c^g$, so that this gas phase holds
$n^g = c^gV^g$. The surface excess amount is

$$
n^\sigma = n - n^g.
$$

When the dividing surface coincides with the adsorbing surface and the adsorption space has volume $V^a$, the amount
adsorbed is

$$
n^a = n^\sigma + c^gV^a.
$$

Manometric and gravimetric experiments measure $n^\sigma$. For a vapour adsorbed at pressures under $0.1$ MPa, with $n^\sigma$
calculated for a dividing surface very close to the adsorbent surface, which requires an accurate void volume
(manometry) or buoyancy (gravimetry), $n^a$ and $n^\sigma$ can be considered almost identical. At higher pressures the
difference cannot be ignored: the report converts experimental excess data into amounts adsorbed provided $V^a$, the volume of the adsorption space, and $V^s$, the volume of the solid adsorbent, are known, and in the aligned
case above the conversion is the displayed relation. At high pressure the excess can pass through a maximum and then
decrease; Murray, Dincă and Long report this for H2 in metal–organic frameworks, typically at 20–40 bar, and attribute it
to gas being packed less efficiently in the pores than in the free volume.

## Context

Graduate level. Excess versus total (absolute) uptake is the bookkeeping behind high-pressure H2 and CH4 capacities reported for metal–organic frameworks.

## Depends on

None.

## Proof depends on

None.

## Expansion

The decomposition is a definition; whether the excess has a maximum depends on how $n^a$ and $c^gV^a$ grow with
pressure. By the displayed relation, $n^\sigma = n^a - c^gV^a$, so between two pressures $p_1 < p_2$ the excess changes by
$\Delta n^a - \Delta(c^gV^a)$ and is lower at $p_2$ exactly when $\Delta(c^gV^a) > \Delta n^a$. In particular, on an interval
where $n^a$ is constant and $c^gV^a$ strictly increases, $n^\sigma$ strictly decreases. An amount adsorbed that merely
approaches a limit does not suffice: $n^a = 2(1 - e^{-p})$ with $c^gV^a = 1 - e^{-p}$ gives $n^\sigma = 1 - e^{-p}$, increasing
at every pressure.

## Sources

- M. Thommes, K. Kaneko, A. V. Neimark, J. P. Olivier, F. Rodriguez-Reinoso, J. Rouquerol and K. S. W. Sing, "Physisorption of gases, with special reference to the evaluation of surface area and pore size distribution (IUPAC Technical Report)", *Pure and Applied Chemistry* 87, 1051–1069 (2015), [doi.org](https://doi.org/10.1515/pac-2014-1117), Section 2: the Gibbs dividing surface bounding the volume $V^g$ of the
  homogeneous gas phase, and the surface excess as $n$ minus $n^g$; manometry and gravimetry determine the surface excess;
  for vapours "under 0.1 MPa" the two amounts can be considered almost identical when the excess is computed with the
  dividing surface "very close to the adsorbent surface", which needs an accurate void volume (manometry) or buoyancy
  (gravimetry); at higher pressures the difference cannot be ignored, and excess data convert into amounts adsorbed when
  $V^a$ and the solid volume $V^s$ are known, by Eqn (1), $n^a = n^\sigma + c^gV^a$, when the dividing surface coincides with
  the adsorbing surface.
- L. J. Murray, M. Dincă and J. R. Long, "Hydrogen storage in metal–organic frameworks", *Chemical Society Reviews* 38, 1294–1314 (2009), [doi.org](https://doi.org/10.1039/b802256a), section "Excess versus total uptake" (since packing in the pores is less efficient than in a free volume, the excess for H2
  "will reach a maximum at some pressure (typically 20–40 bar) and then decrease"; their excess is referred to a free volume
  equal to the total pore volume).
