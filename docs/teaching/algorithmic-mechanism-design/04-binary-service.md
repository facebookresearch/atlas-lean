# Week 4. Recover a price from an allocation curve

**Status:** library theorems; all exercises checked in [`lean/Incentives.lean`](lean/Incentives.lean).

**Objectives.** Derive monotonicity from DSIC by adding two utility inequalities. Define the critical bid of binary service as the infimum of the winning reports, charged only on a win. Prove DSIC and individual rationality for both endpoint conventions and for a bidder who can never win, with no continuity assumption. Relate the critical payment to Myerson's integral payment, including at a losing tie.

**Prerequisites.** Week 2. Declarations: `DSIC`, `myerson_monotone`, `myersonPayment`, `MathlibExt.GameTheory.MechanismDesign.SingleParameter.IsIncentiveCompatibleOn.allocation_monotoneOn`.

**Reading.** CS364A Lecture 3, §§4–5 (Thm. 4.3), and Lecture 4, §1.3.

## Lesson

Fix the other bids. For types `s < t`, adding the two DSIC inequalities cancels the payments and forces `x(s) ≤ x(t)`. For binary service on nonnegative bids the winning reports form an upper set `W`, which may include or exclude its lower endpoint and may be empty. Charge `inf W` on a win and `0` on a loss. If service is possible, a truthful winner has value at least the cutoff and a truthful loser has value at most the cutoff. If nobody can win, nobody is charged, and the infimum of the empty set is never used.

**Library results** (namespace `MathlibExt.GameTheory.MechanismDesign.CriticalBid`).

- `MathlibExt.GameTheory.MechanismDesign.CriticalBid.cutoff`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.allocation`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.payment`.
- `MathlibExt.GameTheory.MechanismDesign.CriticalBid.truthful`: DSIC for every upper set of nonnegative reports.
- `MathlibExt.GameTheory.MechanismDesign.CriticalBid.individuallyRational_normalized`.
- `MathlibExt.GameTheory.MechanismDesign.CriticalBid.myersonPayment_eq`: the critical payment is the integral payment, at either tie.
- `MathlibExt.GameTheory.MechanismDesign.CriticalBid.dsic`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.profile_individuallyRational_normalized`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.profile_myersonPayment_eq`: the same over a bid profile, from monotone own-bid slices.

## Exercises

**4.1 (compute).** Cutoff `3`. For true value `5`, compute the utility of reports `2`, `3`, `5` under `W = [3, ∞)` and `W = (3, ∞)`. Then take true value `3` itself.

*Solution.* `[3, ∞)`: `0, 2, 2`. `(3, ∞)`: `0, 0, 2`. Reporting `2` loses utility `2`. A bidder whose *true value* is `3` gets `0` under both rules, although at `3` one rule serves and charges `3` and the other does not serve. Checked: `ex4_1_utilities`, `ex4_1_value_at_cutoff`.

**4.2 (prove).** Show that the critical payment equals the Myerson payment at the bid `3` under both conventions, and that the rule is truthful for every value and report.

*Solution.* `myersonPayment_eq` applies to both upper sets; the payments are `0` (losing tie) and `3`. The single point `3` changes the allocation at the endpoint but not the integral. Checked: `ex4_2_integral_payment`, `ex4_2_truthful`.

**4.3 (refute).** Show that no payment rule implements "serve exactly the bids at most `3`".

*Solution.* That allocation serves `1` and not `4`, contradicting `myerson_monotone`. Checked: `ex4_3_reverse_cutoff`.

Next: [week 5](05-private-bundle-and-value.md).
