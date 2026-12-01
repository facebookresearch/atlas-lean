# Linearized model of afferent-arteriole autoregulation by the myogenic response and tubuloglomerular feedback

A model of small perturbations of renal blood flow about a reference state. It is designed for computing the transfer
function from perfusion pressure to blood flow. Position $z \in [0, L_{AA}]$ runs along the afferent arteriole.

**Hemodynamics.** The perfusion pressure is $P_{RA}(t) = P_{RA}^{\mathrm{ref}} + \delta\Lambda(t)$ with $\delta \ll 1$.
Blood pressure $P(t, z)$, blood flow $Q(t)$ and resistance per length $r(t, z)$ satisfy Poiseuille's law along the
arteriole, and the efferent arteriole carries the blood flow minus the filtrate:

$$\frac{\partial P}{\partial z} = -Q(t)\, r(t, z), \qquad P(t, 0) = P_{RA}(t), \qquad P(t, L_{AA}) = P_D(t),$$

$$P_D(t) = P_v + \bigl(Q(t) - Q_F(t)\bigr) R_{EA}(t), \qquad R_{EA}(t) = R_{EA}^{\mathrm{ref}} - s_{EA}\bigl(P_D(t) - P_D^{\mathrm{ref}}\bigr),
\qquad Q_F(t) = g\bigl(P_D(t), Q(t)\bigr),$$

with constant venous pressure $P_v$, efferent compliance $s_{EA} > 0$, and a given function $g$ for the single-nephron
filtration rate $Q_F$. The function $g$ is not specified here; it is an input to this model, assumed differentiable at the
reference state. The resistance is $r(t, z) = r^{\mathrm{ref}}(z) + \varepsilon w(t, z)$ with $\varepsilon \ll 1$.

**Vascular resistance.** Write $p(t, z)$ for the pressure perturbation and $c(t)$ for the perturbation of macula densa
chloride. The resistance perturbation, muscle activation $u$, membrane potential $v$ and the myogenic and feedback
currents $i_{MR}$, $i_{TGF}$ satisfy

$$\varepsilon w = s_M u - s_{AA}\, p, \qquad \partial_t u = k_m\,(s_m v - u),$$

$$\partial_t^2 v + \eta_s\, \partial_t v = k_s\bigl(\lambda\, \partial_z^2 v + i_{MR} + i_{TGF} - v\bigr), \qquad
\partial_z v(t, 0) = \partial_z v(t, L_{AA}) = 0,$$

$$\partial_t i_{MR} = k_{MR}\,(s_{MR}\, p - i_{MR}), \qquad \partial_t i_{TGF} = k_{TGF}\,(i_{TGF}^* - i_{TGF}),$$

where the feedback target current acts only on the distal segment of length $L_{TGF}$:

$$i_{TGF}^*(t, z) = \begin{cases} 0, & 0 \le z < L_{AA} - L_{TGF}, \\ s_{TGF}\, c(t), & L_{AA} - L_{TGF} \le z \le L_{AA} . \end{cases}$$

The sensitivities $s_M, s_{AA}, s_m, s_{MR}, s_{TGF}$ are positive constants, as the source states. This page also
takes the rates $k_m, k_s, k_{MR}, k_{TGF}, \eta_s$ and the gap-junctional coupling $\lambda$ to be positive; the
source's values are positive, but it states no sign condition.

**Tubular closure.** In the frequency domain, the macula densa signal is the filtration-rate perturbation $q_F$ passed
through a fixed tubular frequency response: $\hat c(f) = s_{TB}\, h_{TB}(f)\, \hat q_F(f)$ with $s_{TB} > 0$ and, for $f$ in hertz,

$$h_{TB}(f) = e^{-55 i (f + f^2)}\Bigl(1 + 0.90\bigl(e^{-2(f + 275 f^2)} - 1\bigr)\Bigr).$$

The tubular response $h_{TB}$ is a fit to the tubular segment of the source's comprehensive model.

## Depends on

- [Pump power and the Poiseuille pipe law](../../../../Physics/fluid-mechanics/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for the pressure–flow relations

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the original JATS of the NIH author manuscript. It
covers display equations (38)–(44), (48)–(55), (59)–(61) and (68) read as MathML trees, the Section 2.2 text and the
simplified-model parameter table. Eq. (74) is a separate, modified tubular response for a less compliant tubule; the
base response is Eq. (61). The efferent compliance $s_{EA} = s_{AA} L_{AA}$ (Eq. 68) is positive.

The relaxation rate of the feedback current is $k_{TGF}$: the frequency response, Eq. (59), uses it, and the
simplified-model parameter table lists $k_{TGF}$ as a rate in hertz, separately from the sensitivity $s_{TGF}$. Eq. (54)
prints $s_{TGF}$ in its place. The source's leading-order transfer function, Eq. (64), uses constants $B_1$,
$B_2$ defined only in its supplement and a length $l$ not defined in the main text, so it is not stated here. The
comparisons of the two models are numerical.

## Sources

- I. Sgouralis, V. Maroulas and A. T. Layton, "Transfer function analysis of dynamic blood flow control in the rat
  kidney", *Bulletin of Mathematical Biology* 78(5), 923–960 (2016), <https://doi.org/10.1007/s11538-016-0168-y>; PubMed
  Central NIH author manuscript PMC5902684 (NIHMS954641), original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (297,886 bytes, sha256 5402c7f9d0886f814b933110d4e6e198c071e0f8f77cd3564ed8a8334392571e): Section 2.2,
  Eqs. (38)–(61) and (68), and the parameter table.
