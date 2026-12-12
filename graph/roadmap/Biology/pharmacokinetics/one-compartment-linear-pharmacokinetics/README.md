# One-compartment linear pharmacokinetics

## Model and mass balance

- [Elimination rate constant](elim-rate.md)
- [Concentration in the one-compartment model](concentration.md)
- [Mass balance of the linear one-compartment model](add-integral-eq.md)
- [Mass balance of the explicit amount](amount-add-eliminated.md)

## Bolus: concentration and area under the curve

- [Concentration after a bolus](concentration-bolus.md)
- [Finite-horizon AUC](integral-concentration-bolus.md)
- [For CL > 0 the bolus concentration is integrable on the half-line](integrable-on-concentration-bolus.md)
- [Total AUC after a bolus is the dose over the clearance](integral-ici-concentration-bolus.md)
- [The finite-horizon AUC tends to the total AUC](tendsto-integral-concentration-bolus.md)
- [Half-life in terms of clearance and volume](half-life-elim-rate.md)

## Constant infusion and boundary cases

- [For CL > 0, under constant infusion the concentration tends to R / CL](tendsto-concentration.md)
- [Starting at or below the steady state the amount is nondecreasing](amount-monotone.md)
- [With no elimination and no input the amount is constant](amount-rate-zero-input-zero.md)
- [Without elimination a positive input makes the amount unbounded](tendsto-amount-rate-zero-at-top.md)
- [Without elimination a positive input gives no finite limit](not-tendsto-amount-rate-zero.md)
- [Without elimination a nonzero input has no constant solution](not-is-solution-const-rate-zero.md)
- [For k > 0 the amount after a bolus washes out to zero](tendsto-amount-bolus.md)

## Identifying the parameters from bolus observations

- [Absolute bolus reconstruction](bolus-absolute-reconstruction.md)
- [Two exact bolus observations determine volume and clearance](bolus-absolute-injective.md)
- [Normalized washout identifies the elimination rate](normalized-washout-rate.md)
- [Scaling obstruction for separate parameters](normalized-scaling-same-washout.md)

## Repeated dosing

- [Finite-horizon dose budget](dose-budget-from-integral-equation.md)
- [Amount just after the n-th dose of a periodic schedule](post-dose-amount.md)
- [Decay between events](periodic-amount-decay.md)
- [At a dose time the trajectory equals the post-dose amount](post-dose-amount-at-event.md)
- [Post-dose amounts satisfy the affine recurrence](post-dose-amount-succ.md)
- [Without elimination the post-dose amount is n + 1 doses](post-dose-amount-zero-elimination.md)
- [Post-dose closed form for the periodic trajectory](post-dose-amount-closed-form.md)
- [Steady-state post-dose limit](post-dose-tendsto.md)
- [Steady-state trough](trough-tendsto.md)

## Drug concentration under a time-varying supply, and a therapeutic window

- [Drug concentration under a supply schedule](drug-concentration.md)
- [Duhamel form of the drug concentration](drug-concentration-eq-integral.md)
- [The Duhamel integral solves the pharmacokinetic equation](is-solution-drug-concentration.md)
- [Uniqueness: every solution is the Duhamel integral](eq-on-drug-concentration.md)
- [Continuity of the concentration](continuous-on-drug-concentration.md)
- [Classical form of the pharmacokinetic equation](has-deriv-at-drug-concentration.md)
- [A nonnegative supply gives a nonnegative concentration](drug-concentration-nonneg.md)
- [Pointwise bound on the concentration](abs-drug-concentration-le-sqrt.md)
- [Constant infusion](drug-concentration-const.md)
- [Therapeutic window](in-window.md)
- [Loading infusion rate](loading-rate.md)
- [Concentration under the loading infusion](drug-concentration-loading-rate.md)
- [The window is reachable under the compatibility condition](in-window-loading-rate.md)
- [An inverted window is empty](not-in-window-of-lt.md)
- [Ceiling penalty](ceiling-penalty.md)
- [Floor penalty](floor-penalty.md)
- [The ceiling penalty vanishes exactly below the ceiling](ceiling-penalty-eq-zero-iff.md)
- [The floor penalty vanishes exactly above the floor](floor-penalty-eq-zero-iff.md)
- [Derivative of the ceiling penalty](has-deriv-at-ceiling-penalty.md)
- [Derivative of the floor penalty](has-deriv-at-floor-penalty.md)
- [Penalty gradient](penalty-gradient.md)
- [Window penalty functional](window-penalty.md)
- [The window penalty is nonnegative](window-penalty-nonneg.md)
- [The window penalty vanishes on the window](window-penalty-eq-zero-of-in-window.md)
- [The window penalty of a continuous profile vanishes exactly on the window](window-penalty-eq-zero-iff.md)
