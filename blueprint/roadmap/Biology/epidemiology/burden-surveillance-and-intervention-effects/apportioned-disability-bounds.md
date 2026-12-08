# Apportioning the combined disability among co-occurring health states

Let `C` be a finite
set of health states with disability weights `w i ∈ [0, 1]`, with combined disability
`combinedDisability w C = 1 - ∏ i ∈ C, (1 - w i)`. Charge the state `i` the share
`apportionedDisability w C i = w i * (combinedDisability w C / ∑ j ∈ C, w j)`, which is `0` when
`∑ j ∈ C, w j = 0`, by `x / 0 = 0`. Then

* every share of a state of `C` lies between `0` and the state's own weight:
  `0 ≤ apportionedDisability w C i ≤ w i`;
* the shares of the states of `C` sum to the combined disability:
  `∑ i ∈ C, apportionedDisability w C i = combinedDisability w C`;
* when every weight in `C` is `0`, the combined disability and every share are `0`, so the
  convention `x / 0 = 0` loses nothing.

Every weight in `C` is scaled by the same factor `combinedDisability w C / ∑ j ∈ C, w j`: the
proportional reduction of the YLDs of each co-occurring condition in the comorbidity adjustment of
GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, Methods, and
appendix, pp 7–8.
