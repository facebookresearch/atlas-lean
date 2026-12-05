# Depth Gates

Interpret the packed gates on pairs `(number of masks, number of ciphertext products)`
along a longest path of each kind. A mask increments the first coordinate. Multiplication
takes the coordinatewise maximum of its inputs and then increments the second coordinate.
Rotations preserve both depths; additions take the coordinatewise maximum.
