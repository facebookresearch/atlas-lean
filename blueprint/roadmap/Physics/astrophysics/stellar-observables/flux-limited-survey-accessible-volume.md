# Accessible volume of a sharp flux-limited survey

If a survey detects a star four times as luminous as another in the same band, it can see it twice as far away. In transparent Euclidean space this gives the brighter class eight times the accessible volume, even when the two classes are equally common per unit volume.

Let a survey cover a measurable set of directions of solid angle $0<\Omega\leq 4\pi$ as seen by the observer. A steady isotropic point source has luminosity $L>0$ in the survey band. At distance $d>0$ its flux is $F=L/(4\pi d^2)$, the inverse-square relation underlying the [extinction-free distance modulus](distance-modulus.md). Count every source in the footprint with $F\geq F_{\mathrm{lim}}>0$ and no others; assume no further distance cut.

**Statement.** A source in the footprint is detected if and only if $d\leq d_{\max}(L)$. The greatest detectable distance and accessible volume are

$$
d_{\max}(L)=\sqrt{\frac{L}{4\pi F_{\mathrm{lim}}}},\qquad V_{\max}(L)=\frac{\Omega}{3}\left(\frac{L}{4\pi F_{\mathrm{lim}}}\right)^{3/2}.
$$

Indeed, solve the flux inequality for positive $d$ and integrate the volume element $r^2\,dr\,d\omega$ over the footprint from zero to $d_{\max}$. Equality at the detection threshold is included; excluding the observer at $r=0$ does not change the volume. For a class at fixed $L$ with spatially uniform mean number density $n$, the expected count is $nV_{\max}$. Thus the **ratio of expected counts** for two classes of equal positive density is $(L_2/L_1)^{3/2}$ (brighter class in the numerator if $L_2>L_1$). This is not a prediction of the count in any one catalog. Dust, confusion or direction-dependent sensitivity changes the accessible region.

## Depends on

- [The extinction-free distance modulus](distance-modulus.md) supplies the same-band inverse-square observation model.

## Proof depends on

- [The extinction-free distance modulus](distance-modulus.md).

## Sources

- B. Binggeli, A. Sandage and G. A. Tammann, *The Luminosity Function of Galaxies* (1988), [§3.2, Field Galaxies](https://ned.ipac.caltech.edu/level5/Sept01/Binggeli/Bin3_2.html), definition of the volume accessible above a magnitude cutoff. The formula here specializes that argument to Euclidean volume and a uniform flux limit.
