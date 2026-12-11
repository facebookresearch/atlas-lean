# Stochastic free-boundary tumour control model

## Rates and reaction terms

- [Rate functions of the controlled tumour spheroid model](rates.md)
- [Nutrient consumption term](nutrient-uptake.md)
- [Drug consumption term](drug-uptake.md)
- [Volume source of the cell velocity](volume-source.md)
- [Net growth term of proliferating cells](proliferating-growth.md)
- [Net growth term of quiescent cells](quiescent-growth.md)
- [Net growth term of dead cells](dead-growth.md)
- [Cell balance of the deterministic transport equations](cell-balance.md)
- [Volume source times total density](n-mul-volume-source.md)
- [Sum of the stochastic transport growth terms](growth-sum.md)
- [Growth terms balance at total density `N`](growth-sum-eq-zero.md)

## Velocity fields on the fixed ball

- [Radial velocity on the fixed ball](radial-velocity.md)
- [Radial velocity vanishes at the centre](radial-velocity-zero.md)
- [Flux form of the radial velocity](sq-mul-radial-velocity.md)
- [The radial velocity solves the divergence equation](has-deriv-at-sq-mul-radial-velocity.md)
- [Transport velocity on the fixed ball](transport-velocity.md)
- [Transport velocity vanishes on the boundary sphere](transport-velocity-one.md)
- [Transport velocity vanishes at the centre](transport-velocity-zero.md)

## The change of variables to the fixed ball

- [Rescaled time](rescaled-time.md)
- [Derivative of the rescaled time](has-deriv-at-rescaled-time.md)
- [The rescaled time is strictly increasing](strict-mono-rescaled-time.md)
- [Free-boundary law under the change of variables](has-deriv-at-radius.md)

## Multiplicative noise and its pathwise transformation

- [Noise exponent](noise-exponent.md)
- [Itô correction of independent multiplicative noise](ito-correction.md)
- [Itô correction of correlated multiplicative noise](correlated-ito-correction.md)
- [Uncorrelated noise recovers the independent Itô correction](correlated-ito-correction-one.md)
- [The correlated Itô correction is nonnegative](correlated-ito-correction-nonneg.md)
- [The noise exponent vanishes at the start](noise-exponent-initial.md)
- [The noise exponent vanishes on the boundary sphere](noise-exponent-boundary.md)
- [The transformation keeps the zero-flux condition at the centre](has-deriv-at-exp-noise-exponent-mul-zero.md)

## Clipping operators and the projection formulas

- [Clipping operator](clip.md)
- [Clipping lands in the admissible interval](clip-mem.md)
- [Clipping below the interval](clip-of-lt.md)
- [Clipping inside the interval](clip-of-mem.md)
- [Clipping above the interval](clip-of-gt.md)
- [Clipping is 1-Lipschitz](abs-clip-sub-clip-le.md)
- [Variational inequality of the projection](clip-variational.md)
- [The variational inequality characterizes the projection](eq-clip-of-variational.md)
- [The clipped value minimizes the squared distance](sq-clip-sub-le.md)
- [Gap inequality for an admissible value](variational-gap.md)
- [Projection formula from the integrated variational inequality](ae-eq-clip-of-integral-variational.md)

## Admissible controls and the cost functional

- [Rectangle of the fixed-ball variables](rectangle.md)
- [Admissible interior control set](interior-admissible.md)
- [Admissible boundary control set](boundary-admissible.md)
- [Clipped continuous fields are admissible interior controls](clip-mem-interior-admissible.md)
- [Continuously differentiable bounded functions are admissible boundary controls](mem-boundary-admissible-of-cont-diff.md)
- [Weights and targets of the cost functional](cost-data.md)
- [Cost functional of the tumour control problem](cost.md)
- [The cost is nonnegative for nonnegative weights](cost-nonneg.md)
- [Difference quotient of a quadratic control penalty](sq-add-smul-sub-sq.md)

## Small horizons and uniqueness of the optimal control

- [Iterated double-integral estimate on a short horizon](iterate-le-of-double-integral.md)
- [Iterates vanish on a short horizon](tendsto-zero-of-double-integral.md)
- [Unique fixed point of the optimality map](exists-unique-fixed-point-of-lipschitz.md)

## Pathwise optimality and the expected cost

- [A pathwise optimal control minimizes the expected cost](integral-le-of-ae-pathwise-optimal.md)

## Data of the controlled stochastic system

- [The controlled stochastic tumour model](tumour-model.md)
- [Initial and boundary data of the tumour model](initial-data.md)
- [Controls of the tumour model](control.md)
- [Bounds of the admissible controls](control-bounds.md)
- [Admissible controls](admissible.md)
- [Controls agreeing on their domains](eq-on-domain.md)
- [State of the tumour model on the fixed ball](state.md)
- [States agreeing on their domains](eq-on-domain-2.md)
- [Adjoint state of the tumour control problem](adjoint.md)
- [Adjoint states agreeing on their domains](eq-on-domain-3.md)

## Function spaces of the hypotheses and of the solutions

- [Parabolic Hölder condition `C^{α, α/2}`](holder-parabolic.md)
- [Parabolic Hölder space `C^{2+α, 1+α/2}`](holder-parabolic-two.md)
- [Hölder space `C^{1+β}(0, T)`](holder-one.md)
- [Radial derivative on the closed unit interval](radial-deriv.md)
- [Radial Laplacian](radial-laplacian.md)
- [Radial anisotropic Sobolev space `W^{2,1}_p` on the unit ball](radial-sobolev.md)
- [Pathwise strong solution of a radial parabolic equation with multiplicative noise](is-pathwise-parabolic.md)
- [Pathwise classical solution of a transport equation with multiplicative noise](is-pathwise-transport.md)
- [Pathwise solution of a scalar linear equation with multiplicative noise](is-pathwise-scalar.md)

## The controlled state system

- [Volume source of a state](source.md)
- [Radial velocity of a state](velocity.md)
- [Transport velocity of a state](cell-velocity.md)
- [Radius noise path](radius-noise.md)
- [Itô correction of the radius noise](radius-correction.md)
- [Pathwise solution of the controlled stochastic tumour system](is-pathwise-state.md)

## The adjoint system

- [Arguments of the reaction terms along a state](args-at.md)
- [Partial derivative of a reaction term](partial-at.md)
- [Nutrient reaction term `f₁ = η² f(c, p, q)`](nutrient-term.md)
- [Drug reaction term `g₁ = η² g(w, p, q)`](drug-term.md)
- [Proliferating growth term `G₁`](growth-p.md)
- [Quiescent growth term `G₂`](growth-q.md)
- [Dead-cell growth term `G₃`](growth-a.md)
- [Radius-source term `η³ h`](source-cube.md)
- [Velocity-source term `η² h`](source-sq.md)
- [Boundary-velocity coupling `F₁*`](coupling-f.md)
- [Density-gradient pairing `φ`](density-pairing.md)
- [Transport-velocity coupling `A₁*`](coupling-a.md)
- [Adjoint coupling in the variable `j`](coupling.md)
- [Radius-adjoint forcing `h*`](radius-forcing.md)
- [Divergence of the transport velocity](cell-velocity-div.md)
- [Pathwise solution of the stochastic adjoint system](is-pathwise-adjoint.md)

## The optimal control problem

- [Projection formulas of the optimal control](satisfies-projection.md)
- [Pathwise optimal control](is-optimal-control.md)

## Hypotheses of the source

- [Hypotheses of the stochastic tumour control theorems](hypotheses.md)

## Lipschitz bounds on differences

- [Bounded control differences on `(0, τ)`](diff-bounded.md)
- [Sum of the sup-norms of state differences on `(0, τ)`](diff-sum-le.md)
- [Control differences dominated by a time profile](diff-profile.md)
- [Sum of the sup-norms of adjoint differences at time `τ`](diff-pow-le.md)
