# Orientation codes

`decodeOrientation c` reads the code `c` of an orientation: `0` for an
unknown orientation (`none`), `1` for the original orientation (`some true`) and `2` for the
reverse complement (`some false`); every other code is invalid and gives `none`.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2.
