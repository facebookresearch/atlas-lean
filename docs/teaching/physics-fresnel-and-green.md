# Fresnel's bright spot and Green's reciprocity

Two pre-1900 results that this graph states as precise tasks: the bright spot on the axis behind an opaque disk, predicted from Fresnel's wave theory of diffraction (Fresnel's 1818 prize memoir, Poisson's objection, Arago's observation), and Green's reciprocity theorem of 1828 with its consequence that the capacitance matrix of a system of conductors is symmetric. The pages are planned statements with their assumptions and prerequisites; none is formalized yet.

## Teaching path

**Fresnel diffraction**, in [waves and acoustics](../../blueprint/roadmap/Physics/waves-and-acoustics/README.md):

1. [Fresnel diffraction field of a planar screen](../../blueprint/roadmap/Physics/waves-and-acoustics/fresnel-diffraction/fresnel-diffraction-field-of-a-planar-screen.md) fixes the model: a scalar field, Kirchhoff's boundary values, the paraxial kernel, and illumination by a coherent collimated beam of Gaussian profile. Its width is sent to infinity to obtain plane-wave results, so that integrals over unbounded screens have a meaning.
2. [Babinet complementarity and the on-axis field of a circular aperture](../../blueprint/roadmap/Physics/waves-and-acoustics/fresnel-diffraction/babinet-complementarity-and-the-circular-aperture.md): complementary screens add up to the free beam, and the on-axis intensity of a circular aperture is $4\sin^2(\pi N/2)$ in terms of the Fresnel number $N$.
3. [The Poisson–Arago spot behind an opaque disk](../../blueprint/roadmap/Physics/waves-and-acoustics/fresnel-diffraction/poisson-arago-spot-behind-an-opaque-disk.md): In the special case of plane-wave illumination, the on-axis spot behind the disk is as bright as the unobstructed beam. For a Gaussian beam the corresponding intensity ratio is $e^{-2\varepsilon a^2}$.

**Green's reciprocity**, in [electrostatics](../../blueprint/roadmap/Physics/fields-electromagnetism/electrostatics/README.md):

1. [Referenced conductor system in a linear dielectric](../../blueprint/roadmap/Physics/fields-electromagnetism/electrostatics/referenced-conductor-system-in-a-linear-dielectric.md) fixes the setting: conductors at constant potentials in a charge-free dielectric with symmetric, uniformly positive permittivity, with potentials referred to infinity or to a grounded enclosure.
2. [Green's reciprocity theorem for conductors](../../blueprint/roadmap/Physics/fields-electromagnetism/electrostatics/green-reciprocity-theorem-for-conductors.md): $\sum_iW_iQ_i=\sum_iV_iP_i$, both equal to the mutual field energy.
3. [The capacitance matrix is symmetric and positive definite](../../blueprint/roadmap/Physics/fields-electromagnetism/electrostatics/capacitance-matrix-is-symmetric-and-positive-definite.md): charges are $Q=CV$, with $C$ symmetric and, for a connected field region, positive definite.

## Limits

- In the plane-wave limit the on-axis spot has the unobstructed intensity; for a finite Gaussian profile use the explicit attenuation factor above. The statement assumes monochromatic coherent illumination and a circular disk in the scalar paraxial model. It makes no claim about off-axis intensity, finite source size, edge imperfections or the accuracy of this model for a real screen.
- The reciprocity pages assume a $C^1$ symmetric permittivity without jumps at interfaces, conductor potentials referred to a fixed reference, and, for the capacitance matrix, that the unit-potential solutions exist. The signs of the off-diagonal capacitance coefficients and that existence are separate targets.

## Reuse

- The unobstructed Fresnel beam uses Mathlib’s [`GaussianFourier.integral_cexp_neg_mul_sq_norm_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L315). It evaluates the complex Gaussian integral with the required linear term on the transverse plane. It does not by itself give complementarity or the field behind the disk.
- The reciprocity pages derive uniqueness from the energy identity rather than restating [uniqueness for the Dirichlet problem](../../blueprint/roadmap/Analysis/potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md). They sit beside the [field energy of a charge distribution](../../blueprint/roadmap/Physics/fields-electromagnetism/electrostatics/electrostatic-field-energy.md).

## Sources

- F. Arago, report of the 1819 diffraction prize commission, *Annales de Chimie et de Physique* (2nd series) 11, pp. 5–30, 1819.
- J. E. Harvey and J. L. Forgham, "The spot of Arago: New relevance for an old phenomenon", *American Journal of Physics* 52, pp. 243–247, 1984, doi:[10.1119/1.13681](https://doi.org/10.1119/1.13681).
- T. Reisinger, P. M. Leufke, H. Gleiter and H. Hahn, "On the relative intensity of Poisson's spot", *New Journal of Physics* 19, 033022, 2017, doi:[10.1088/1367-2630/aa5e7f](https://doi.org/10.1088/1367-2630/aa5e7f).
- M. Born and E. Wolf, *Principles of Optics*, 7th edition, Cambridge University Press, 1999, Chapter 8.
- G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of Electricity and Magnetism*, Nottingham, 1828, [arXiv:0807.0088](https://arxiv.org/abs/0807.0088v1), Articles 3–6.
- J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1, Clarendon Press, Oxford, 1873, Articles 86–88, [Wikisource](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3).
