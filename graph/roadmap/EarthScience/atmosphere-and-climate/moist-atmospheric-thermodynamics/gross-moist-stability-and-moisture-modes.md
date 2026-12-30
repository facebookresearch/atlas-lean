# Gross moist stability and the growth of moisture modes

When does transport amplify a moisture perturbation? This node separates the diagnosis of energy transport during convective self-aggregation from the prediction of mode growth in a specified dynamical model.

## Depends on

- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md)
- [Weak temperature gradient balance for dry static energy](weak-temperature-gradient-balance.md)
- [Advective contribution to the self-aggregation variance budget](self-aggregation-advection.md)

## Proof depends on

None.

## Expansion

- Define gross moist stability for a specified circulation, including the transport sign, the normalization and the treatment of zero flow. Distinguish a column budget from a local contribution to spatial variance.
- For a model with weak temperature gradients, specify a reference state, moisture and heating responses, and a perturbation growth rate. Determine what follows from the stability measure's sign under those assumptions, separating a simulated feedback from a criterion for instability.
- Treat propagation and growth in a Madden–Julian oscillation model separately. Identify the wave dynamics and feedbacks required before relating that mode to self-aggregation.

## Remarks

The source's claims beyond the statement above. Beucler, Cronin and Emanuel leave gross moist stability undefined for their motionless reference state. For a disturbed column they discuss the possibility that a negative value permits a perturbation in column moist static energy to grow (§2.2, p. 1928, after (9)). Wing and Emanuel simulated convection over a 305 K sea surface in a nonrotating square domain, 768 km on each side. In the domain-mean variance budget for column energy including ice, they estimated the advective contribution as a residual. They divided each day's domain-mean residual by that day's spatial variance of column energy before taking a five-day running mean. The smoothed curve shows early damping followed by amplification over days 25–60 (§3, paragraph 16; §5.3, paragraph 27; §6, paragraphs 29–30 and Fig. 5, PDF pp. 4, 7–8). In their nonrotating channel experiments (12,288 km by 192 km, sea surface temperatures from 280 to 310 K), Wing and Cronin report a generally damping contribution throughout. They qualify this for the 310 K run: after its midpoint the contribution fluctuated around zero (§3, PDF pp. 2–3; §5.3, PDF pp. 6–7, Fig. 4(g)).

## Sources

- T. Beucler, T. Cronin and K. Emanuel, [*A Linear Response Framework for Radiative-Convective Instability*](https://texmex.mit.edu/pub/emanuel/PAPERS/Beucler_et_al_2018.pdf), Journal of Advances in Modeling Earth Systems 10 (2018), §§2.1–2.2, pp. 1926–1928, (2)–(9) and the discussion after (9) (moisture response and limits of the stability argument).
- A. A. Wing and K. A. Emanuel, [*Physical mechanisms controlling self-aggregation of convection in idealized numerical modeling simulations*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_Emanuel_2014.pdf), Journal of Advances in Modeling Earth Systems, 14-page PDF marked accepted 15 November 2013, §3, paragraphs 15–16, PDF pp. 3–4 (square domain); §5.1, (9), PDF p. 6 (variance budget); §5.3, paragraph 27, PDF p. 7 (daily averaging); §6, paragraphs 29–30 and Fig. 5 with caption, PDF pp. 7–8 (variance normalisation, smoothing and sign of the residual).
- A. A. Wing and T. W. Cronin, [*Self-aggregation of convection in long channel geometry*](https://web.mit.edu/~twcronin/www/document/WingCronin2015.pdf), Quarterly Journal of the Royal Meteorological Society 142 (2016), 15-page author PDF dated 2015, §3, PDF pp. 2–3 (channel design); §5.1, (3)–(4), PDF pp. 4–5 (normalised variance budget); §5.3, PDF pp. 6–7 and Fig. 4(a)–(g) (transport, including the warmest case).
- A. A. Wing, K. Emanuel, C. E. Holloway and C. Muller, [*Convective Self-Aggregation in Numerical Simulations: A Review*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_etal_2017.pdf), Surveys in Geophysics (2017), §3.4, PDF pp. 15–16 (different signs of advective feedback); §5.4, PDF pp. 21–22 (possible links with Madden–Julian dynamics).
- Background: A. H. Sobel, J. Nilsson and L. M. Polvani, *The Weak Temperature Gradient Approximation and Balanced Tropical Moisture Waves*, Journal of the Atmospheric Sciences 58 (2001), pp. 3650–3665 (not read; unverified).
