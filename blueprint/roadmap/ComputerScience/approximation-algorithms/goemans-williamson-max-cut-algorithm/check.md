# Check

Accept a certificate when its assignment cuts at least half the total weight. The check
recomputes the cut weight of the assignment and ignores the trace, so it validates the assignment
only: a certificate with a forged trace and a good assignment passes. The statements about the
trace hold for the output of `conditionalCut`, not for every certificate.
