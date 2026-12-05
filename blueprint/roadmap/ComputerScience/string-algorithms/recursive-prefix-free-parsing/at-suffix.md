# At Suffix

Scan `s` followed by the supplied width's all-bottom terminal window, which `trigger` accepts.
The first field is the letters through the first accepted window. The second lists full phrase
occurrences starting at that window, not dictionary ranks. For a real row of the padded text,
start immediately after its designated predecessor: mapping those occurrences to their ranks
then gives the rank-parse suffix *after* the owning phrase. Starting at the predecessor instead
can retain that phrase.
