# Local Pair Check

Compare the head data of two leaves: `none` when either local node is missing or the
heads are incompatible. Matching `end` heads give no continuation pairs; matching send or
receive heads require equal peer and sort, and matching choice heads require equal peer and
label set. Successful action and choice checks return pairs of representative leaves of the
continuations, paired by first label lookup for choices; the continuation positions need
not agree.
