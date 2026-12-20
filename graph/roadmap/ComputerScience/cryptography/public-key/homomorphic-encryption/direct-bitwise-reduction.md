# Direct Bitwise Reduction

The direct hybrid reduction: choose a uniform coordinate, challenge on the two message
bits there, and encrypt all other coordinates independently with the public key. Coordinates
before the challenge use the second word, and coordinates after it use the first word. For
empty words, challenge on `false` twice.
