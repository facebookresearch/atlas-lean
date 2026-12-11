# Minrun c Int Mask truncation regression

At exponent 33 the selected 32-bit transcription mask no longer agrees with the
ideal full-width mask: the second actual target is 63 rather than 64.  This is
kernel-checked executable evidence that the width restriction on exact
equivalence is substantive.
