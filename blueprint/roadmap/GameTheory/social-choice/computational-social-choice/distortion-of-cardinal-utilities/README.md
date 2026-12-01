# Distortion of cardinal utilities

When voters hold nonnegative integer utilities with a common sum but report only the induced rankings, a positional scoring rule whose second-place score is at least the average of the other scores, such as Borda or veto, can elect a candidate of zero total utility while another candidate has positive total utility, for infinitely many electorate sizes; and no voting rule at all is exact, even with three voters and two candidates.

## Idea

A ranking forgets intensities, so a voting rule sees the same ballots under many utility profiles and must sometimes elect a candidate whose total utility is smaller than the best. Procaccia and Rosenschein measure this loss by the *distortion*, the worst ratio between the best total utility and the winner's, over utility profiles in which every voter's utilities add up to the same amount and over rankings consistent with them. Placing one candidate second on every ballot, behind a different favourite for each group of voters, lets a rule that rewards second places elect a candidate nobody values.

## Statements

- [Scoring rules with unbounded distortion](scoring-rules-with-unbounded-distortion.md)
- [Borda and veto have unbounded distortion](borda-and-veto-have-unbounded-distortion.md): the main examples
- [No voting rule has distortion one](no-voting-rule-has-distortion-one.md): already for three voters and two candidates
- [Distortion of a voting rule](distortion-of-a-voting-rule.md): the definitions

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>.
