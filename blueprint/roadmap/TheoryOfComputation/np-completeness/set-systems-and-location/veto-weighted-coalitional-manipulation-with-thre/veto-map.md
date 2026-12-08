# Veto Map

On any bit string, first apply the total PARTITION-to-SUBSET-SUM map `reduceToSubsetSum`,
then apply `vetoFrame` to re-encode that output as a three-candidate veto election.
