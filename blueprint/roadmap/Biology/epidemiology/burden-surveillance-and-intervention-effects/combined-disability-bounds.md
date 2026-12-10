# Bounds on the combined disability of co-occurring health states

Let `C` be a finite set
of health states with disability weights `w i ∈ [0, 1]`, and
`combinedDisability w C = 1 - ∏ i ∈ C, (1 - w i)` their combined disability, which is `0` for the
empty set. Then

* `0 ≤ combinedDisability w C`, and every weight in `C`, hence the largest, is at most it:
  `w i ≤ combinedDisability w C` for `i ∈ C`;
* `combinedDisability w C ≤ min 1 (∑ i ∈ C, w i)`;
* `combinedDisability w C = ∑ i ∈ C, w i` exactly when at most one weight in `C` is positive;
* the bound `combinedDisability w C ≤ min 1 (∑ i ∈ C, w i)` is strict when no weight in `C` is `1`
  and at least two weights in `C` are positive;
* it is an equality exactly in the other cases, when some weight in `C` is `1` or at most one
  weight in `C` is positive; for the weights `1`, `1 / 2` and `1 / 2`, say,
  `combinedDisability w C = 1 = min 1 2`.

The rule composes disabilities on the remaining-health scale: a state of weight `w` leaves the
fraction `1 - w` of full health. GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5
(2023), e508–e522, adjust their YLDs for comorbidity by simulating the co-occurring health states
(Methods) and reducing the YLDs of each co-occurring condition proportionally (appendix,
pp 7–8).
