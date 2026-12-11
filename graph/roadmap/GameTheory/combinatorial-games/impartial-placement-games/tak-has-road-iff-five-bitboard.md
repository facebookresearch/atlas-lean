# Bitboard test for a road on a $5\times5$ Tak board

Number the cells in row-major
order, starting at bit 0, and let the set bits of `b` give exactly the occupied cells of `S`.
Flooding from the occupied cells of the first column or first row, adding adjacent occupied
cells at each step, detects a road exactly when the flood meets the opposite edge after
25 steps. The column masks are `0x108421` and `0x1084210`, and the row masks are `0x1f`
and `0x1f00000`.
