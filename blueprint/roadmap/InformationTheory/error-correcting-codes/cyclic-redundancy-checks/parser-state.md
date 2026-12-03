# Parser State

The parser state: phase, serial CRC register over the body so far,
and the number of body bits received in the current frame, saturating
at `l + r + 1`.
