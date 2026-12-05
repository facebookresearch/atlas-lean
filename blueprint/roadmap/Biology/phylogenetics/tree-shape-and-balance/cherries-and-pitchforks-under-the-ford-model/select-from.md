# Select From

First edge whose cumulative weight strictly exceeds the threshold `t`,
scanning from accumulated weight `c`. Returns the last edge when the threshold
is never exceeded (in particular on the null uniform event `u = 1`), and the
root edge for the empty list.
