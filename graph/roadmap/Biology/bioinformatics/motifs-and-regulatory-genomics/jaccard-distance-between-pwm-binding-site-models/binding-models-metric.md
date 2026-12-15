# Jaccard metric on thresholded PWM models

For a background `B` (an i.i.d. law with
positive letter masses, equal on complementary letters), the all-shifts distance `distance B` is
a pseudometric on PWM-threshold pairs (each accepting a nonempty set of words, as `Model`
requires, so that every Jaccard ratio has a positive denominator): `distance B M M = 0`,
`distance B M N = distance B N M` and `distance B M O ≤ distance B M N + distance B N O`. It
descends to a metric on `BindingModels B`: the distance between the classes of `M` and `N` is
`distance B M N`, and two classes at distance zero are equal. Two models have the same class
exactly when their word sets agree after padding both with zero columns to a common width and
optionally reverse-complementing the second.
