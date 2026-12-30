# Constitutional supercooling ahead of a planar freezing front

Fix a time $t>0$ in the planar solute rejection model. Let $h=h(t)$ be the front position and use $z$ increasing into the liquid. Let $T$ denote temperature, $C$ the liquid solute concentration and $T_L(C)=-\Gamma C$ the liquidus, with $\Gamma>0$. Assume $0\le C\le C_E$ both at the liquid trace and throughout some interval $h<z<h+r$, $r>0$, where $C_E$ is the eutectic concentration. Use only this primary branch of the liquidus. The front satisfies $T(h^+,t)=T_L(C(h^+,t))$ by local equilibrium. Assume that $T$ and $C$ have finite right derivatives in $z$ there.

If the liquidus gradient exceeds the temperature gradient at the front on the liquid side,

$$
\partial_z T(h^+,t)<-\Gamma\,\partial_z C(h^+,t),
$$

then there is an $\varepsilon$ with $0<\varepsilon\le r$ such that

$$
T(z,t)<T_L(C(z,t))\qquad (h<z<h+\varepsilon).
$$

This is **constitutional supercooling** next to the front.

## Depends on

- [Solute rejection at a planar freezing front](solute-rejection-at-a-planar-freezing-front.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Worster uses this test to decide when to introduce a [mushy layer](diffusive-mushy-layer-balances.md) in the model. The paper distinguishes that choice from the linear instability test for a front moving at constant speed without surface tension (§4, p. 488, (4.1)–(4.3)).

## Sources

- M. G. Worster, [*Solidification of an alloy from a cooled boundary*](https://www.damtp.cam.ac.uk/user/mgw1/5.pdf), Journal of Fluid Mechanics **167** (1986), §2, figure 1(b), p. 483 and (2.1), p. 484 for the branch; §3, figure 2(a), p. 485 and (3.5), p. 486; §4, p. 488, (4.1) and the preceding paragraph. The interval spells out how close to the front the conclusion applies; the criterion is sufficient, not asserted necessary.
