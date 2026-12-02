# Distortion of cardinal utilities

When voters hold nonnegative integer utilities with a common sum but report only the induced rankings, and ties in the election are broken toward a candidate of least total utility, a positional scoring rule with integer scores on $m \ge 3$ candidates whose second-place score is at least the average of the other scores, such as Borda or veto, can elect a candidate of zero total utility while every other candidate has positive total utility, whenever the number of voters is a positive multiple of $m - 1$; and every voting rule for three voters and two candidates has distortion greater than $1$.

## Idea

A ranking forgets intensities, so a voting rule sees the same ballots under many utility profiles and must sometimes elect a candidate whose total utility is smaller than the best. Procaccia and Rosenschein measure this loss by the *distortion*, the worst ratio between the best total utility and the winner's, over utility profiles in which every voter's utilities add up to the same amount and over rankings consistent with them. Placing one candidate second on every ballot, behind a different favourite for each group of voters, lets a rule that rewards second places elect a candidate nobody values.

## Statements

- [Scoring rules with unbounded distortion](scoring-rules-with-unbounded-distortion.md)
- [Borda and veto have unbounded distortion](borda-and-veto-have-unbounded-distortion.md): the main examples
- [No voting rule has distortion one](no-voting-rule-has-distortion-one.md): already for three voters and two candidates
- [Distortion of a voting rule](distortion-of-a-voting-rule.md): the definitions

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>; published version, on A. D. Procaccia's page: <https://procaccia.info/wp-content/uploads/2020/02/distortion.pdf>.
