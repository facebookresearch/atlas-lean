# Dictionary

Lexicographically sorted distinct full phrases of the doubly padded text. A cut is made at
**each occurrence of a length-`w` window** accepted by `rule` or equal to the all-bottom window.
Accepting a list of another length creates no cut, even if that list occurs in the text.
