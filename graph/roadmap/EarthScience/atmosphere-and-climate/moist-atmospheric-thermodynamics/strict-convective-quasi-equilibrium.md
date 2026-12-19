# Saturation entropy profile in a linearised convection model

Emanuel, Neelin and Bretherton impose a **saturation entropy profile constraint** in their analysis of small disturbances about a resting atmosphere. They use it to replace the saturation entropy field by the entropy of subcloud air in the equation for vertical motion (§4(a), p. 1127, (27)–(28)).

Fix a column and a time. Let $I\subset (0,\infty)$ be the nonempty pressure interval occupied by the convecting layer above cloud base. Take two inputs on the same specific entropy scale, with a common reference value:

- $s_b\in\mathbb R$, the actual specific entropy of a parcel starting below cloud base;
- $s^*:I\to\mathbb R$, the specific entropy at saturation for the ambient temperature and pressure at each level.

The model assumes that the parcel conserves entropy on ascent and is saturated in the cloud. The condition on the **ambient profile** is

$$
s^*(p)=s_b \qquad\text{for every }p\in I.
$$

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Emanuel, Neelin and Bretherton formulate strict quasi-equilibrium in terms of a different quantity: their CAPE has approximately zero time derivative as seen by an observer moving horizontally with the air at the parcel's starting level (§4, pp. 1122–1123, (14)–(15)). They express $s_b$ using [equivalent potential temperature](equivalent-potential-temperature.md) (§4, p. 1123, after (17)).

## Sources

- K. A. Emanuel, J. D. Neelin and C. S. Bretherton, [*On large-scale circulations in convecting atmospheres*](https://texmex.mit.edu/pub/emanuel/PAPERS/enb.pdf), Quarterly Journal of the Royal Meteorological Society 120 (July 1994), §4, p. 1123, after (17) (parcel assumptions); §4(a), p. 1127, before (24) (linearisation) and between (27) and (28) (profile equality). Taking both entropies directly on one scale is the convention here; no formula for converting temperature to entropy is required.
- K. Emanuel, [*Quasi-Equilibrium Dynamics of the Tropical Atmosphere*](https://texmex.mit.edu/pub/emanuel/PAPERS/chapter7.pdf), in *The Global Circulation of the Atmosphere*, Princeton University Press (2007), chapter PDF dated 5 April 2007, §7.3.4, p. 195, paragraph before (7.2) (meaning of saturation entropy and its vertical uniformity).
