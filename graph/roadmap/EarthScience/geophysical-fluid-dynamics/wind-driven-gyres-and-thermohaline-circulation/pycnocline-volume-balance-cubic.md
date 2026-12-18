# Cubic volume balance for the Atlantic pycnocline

In Levermann and Griesel's formulation of the Gnanadesikan model, a single depth
$D>0$ describes the pycnocline throughout the Atlantic and the thickness of the
northward flow. Let $g>0$ be gravitational acceleration. Prescribe the
North Atlantic density contrast $\Delta\rho$ using densities at depth $D$
or deeper, subtracting the lower-latitude density from the northern one.
Use nonnegative coefficients $\gamma_n,\gamma_e,\gamma_{gm},\gamma_u$, with
$\gamma_u=K_v A_u$ for diapycnal diffusivity $K_v\geq 0$ and upwelling area
$A_u>0$. All quantities are real.

Take the following volume transports:

- signed transport $T_n=\gamma_n g\Delta\rho\,D^2$, positive for northward
  flow feeding northern sinking, with $T_n\geq 0$ required here;
- Southern Ocean Ekman upwelling $T_s^{(e)}=L_x\tau/(\rho f_*)=2\gamma_e$,
  where $L_x>0$ is the length of the latitude circle through Drake Passage,
  $\tau\geq 0$ the eastward wind stress, $\rho>0$ the water density and
  $f_*>0$ the magnitude of the local Coriolis parameter;
- the opposing Gent–McWilliams eddy return flow $T_s^{(gm)}=\gamma_{gm}D$;
- tropical upwelling $T_u=\gamma_u/D$.

If volume is in balance, $T_n+T_s^{(gm)}=T_s^{(e)}+T_u$, then $D$ satisfies

$$
\gamma_n g\Delta\rho\,D^3+\gamma_{gm}D^2-2\gamma_eD-\gamma_u=0.
$$

## Depends on

- [Vertically integrated Ekman transport](../ekman-transport-and-ekman-pumping/ekman-transport.md)

## Proof depends on

None.

## Sources

- A. Levermann and A. Griesel, [*Solution of a model for the oceanic pycnocline depth: Scaling of overturning strength and meridional pressure difference*](https://www.pik-potsdam.de/~anders/publications/levermann_griesel04.pdf), Geophysical Research Letters 31 (2004), L17302, §1, paragraph 3, pp. 1–2, equations (1)–(5), and §2, paragraph 4, p. 2, equation (8) and its discussion of the physical solution.
- A. Levermann and J. J. Fürst, [*Atlantic pycnocline theory scrutinized using a coupled climate model*](https://www.pik-potsdam.de/~anders/publications/levermann_fuerst10.pdf), Geophysical Research Letters 37 (2010), L14602, §1, paragraphs 2–3, pp. 1–2, equations (1)–(3), and §2, paragraph 6, p. 2, for the sampling depth and the prescribed density contrast.
- J. J. Fürst and A. Levermann, [*A minimal model for wind- and mixing-driven overturning: threshold behavior for both driving mechanisms*](https://www.pik-potsdam.de/~anders/publications/fuerst_levermann12.pdf), Climate Dynamics 38 (2012), 239–260, §2.1, p. 241, equation (2) and the paragraph following (5), for the Coriolis magnitude and the order of subtraction only, not the box model's sampling convention.
