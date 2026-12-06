# Injectivity of a quotient comparison gives a kernel lift

Let $n\in\mathbb N$ and let $q:R^n\to M$ be surjective over a commutative ring, let $K=\ker q$, and let $A$ be any set. If $\chi_M^A$ is injective, then $\chi_K^A$ is surjective. No finite-generation or finite-presentation hypothesis on $K$ is imposed.

## Proof sketch

For $y\in K^A$, use the finite-free comparison to lift its image in $(R^n)^A$ to $z\in R^n\otimes_RR^A$. Naturality shows $\chi_M^A((q\otimes1)z)=0$, so injectivity forces $(q\otimes1)z=0$. Tensor right exactness for $K\to R^n\to M$ gives $w\in K\otimes_RR^A$ mapping to $z$. Naturality and coordinatewise injectivity of $K\hookrightarrow R^n$ then give $\chi_K^A(w)=y$.

## Depends on

- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [module](../../module.md)

## Proof depends on

- [Scalar-power comparison is natural in the module](scalar-power-comparison-naturality.md)
- [The scalar comparison is the product comparison followed by unit maps](product-and-scalar-power-comparison.md)
- [Pi Right Hom finite Free bijective](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-finite-free-bijective.md)
- [Tensoring on the right preserves a right-exact pair](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206), 059K(4)⇒(1), expanded kernel diagram chase.
