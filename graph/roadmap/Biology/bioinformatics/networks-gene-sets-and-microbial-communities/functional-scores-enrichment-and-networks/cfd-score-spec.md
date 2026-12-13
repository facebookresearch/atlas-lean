# Properties of the cutting frequency determination score

The score follows Doench et al.
(2016, Methods, “Cutting Frequency Determination (CFD) score”); the four properties below are
derived here from its definition. Let the motif activity `aPAM` of a guide–site pair and the
activities `a p (t p)` at every position `p` lie in `[0, 1]`. Then:

1. a site with no mismatch scores `aPAM`, so a perfectly matched site with a canonical motif,
   `aPAM = 1`, scores `1`;
2. the score of the pair lies in `[0, 1]`;
3. inserting a position not already in the set multiplies the model score by that position’s factor;
4. the score is nonincreasing as the set of mismatched positions grows.
