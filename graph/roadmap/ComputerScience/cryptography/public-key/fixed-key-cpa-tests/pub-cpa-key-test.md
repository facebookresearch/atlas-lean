# Public-key test from a CPA adversary

On input `pk`, run `pubCpaGame` with public key fixed
at `pk`, encryption `enc` and adversary `A`, and output whether `A` guessed the fair challenge bit.
The dummy secret key and always-failing decryption are not used by this game.
